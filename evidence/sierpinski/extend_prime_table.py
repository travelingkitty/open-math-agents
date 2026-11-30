"""Generate and kernel-check Proth certificates for the next coefficients in the table."""
from pathlib import Path
import argparse, hashlib, os, subprocess, sys

root = Path(__file__).resolve().parent
folder = root/'prime-extension'
folder.mkdir(exist_ok=True)
lean = os.environ.get('LEAN', 'lean')
search = [str(folder), str(root), str(root/'numeric-objects')]
if os.environ.get('LEAN_PATH'):
    search.append(os.environ['LEAN_PATH'])
env = dict(os.environ, LEAN_PATH=os.pathsep.join(search), LEAN_NUM_THREADS='1')

def compile_source(name, source, cap=900):
    path = folder/(name+'.lean')
    obj = folder/(name+'.olean')
    log = folder/(name+'.log')
    stamp = folder/(name+'.sha256')
    digest = hashlib.sha256(source.encode()).hexdigest()
    if obj.is_file() and stamp.is_file() and stamp.read_text()==digest and path.read_text()==source:
        return
    path.write_text(source)
    partial = folder/(name+'.fresh.olean')
    with log.open('w') as output:
        result = subprocess.run([lean,'-j','1','-M',str(cap),'-o',str(partial),path.name],cwd=folder,env=env,stdout=output,stderr=subprocess.STDOUT)
    report = log.read_text()
    if result.returncode or 'sorryAx' in report or 'error:' in report:
        raise RuntimeError(f'{name} failed: {report[-900:]}')
    partial.replace(obj)
    stamp.write_text(digest)

def load_checkpoints(k, n, spacing):
    file = folder/f'{k}.checkpoints'
    if not file.exists():
        partial = file.with_suffix('.pending')
        with partial.open('w') as output:
            subprocess.run([lean,'-j','1','--run','CheckpointGenerator.lean',str(k),str(n),str(spacing)],cwd=root,env=env,stdout=output,check=True)
        partial.replace(file)
    lines = [s.split() for s in file.read_text().splitlines()]
    expected = [min(t,n-1) for t in range(spacing, n-1+spacing, spacing)]
    if [int(pos) for pos,_ in lines] != expected or int(lines[-1][1],16) != k<<n:
        raise ValueError(f'Incomplete or inconsistent checkpoint file for {k}')
    return lines

def compose(leaves,k,n):
    if len(leaves)==1:
        return leaves[0]
    half=len(leaves)//2
    a, left=compose(leaves[:half],k,n)
    b, right=compose(leaves[half:],k,n)
    return a+b, f'(ProthCheckpoint.appendSteps (k := {k}) (n := {n}) (i := {a}) (j := {b}) {left} {right})'

def build_points(name, namespace, definitions, group_size):
    groups = []
    for start in range(0, len(definitions), group_size):
        chunk = definitions[start:start+group_size]
        module = name + 'Points' + str(len(groups))
        source = '\n'.join([f'import CheckpointArithmetic\n\nnamespace {namespace}\n', *chunk,
                            f'end {namespace}\n'])
        compile_source(module, source)
        groups.append(module)
    return groups


def large_hex_nat(digits):
    """Write a residue as a balanced sum of hexadecimal chunks in Lean."""
    width = 4096
    if len(digits) <= width:
        return '0x' + digits
    blocks = (len(digits) + width - 1) // width
    lower = (blocks // 2) * width
    high_term = large_hex_nat(digits[:-lower])
    low_term = large_hex_nat(digits[-lower:])
    return f'(({high_term} <<< {4 * lower}) + {low_term})'


def verify_row(k,n,group_size=None):
    # Very large prime witnesses only retain the residues used by the proof.
    spacing = max(1,135000000//n) if n >= 300000 else 256
    raw = load_checkpoints(k,n,spacing)
    stride = spacing * max(1, (135000000//n)//spacing)
    points = [(int(t),v) for t,v in raw if int(t)%stride==0 or int(t)==n-1]
    name=f'Checkpoint{k}'; ns=f'ProthCheckpoint.K{k}'
    definitions = [f'import CheckpointArithmetic\n\nnamespace {ns}\n',f'def p0 : Nat := 3^{k} % ({k}*2^{n}+1)']
    checks=[]; previous=0
    for j,(step,value) in enumerate(points,1):
        if step == n-1:
            lit = f'{k} <<< {n}'
        elif n >= 300000:
            lit = large_hex_nat(value)
        else:
            lit = '0x' + value
        definitions.append(f'def p{j} : Nat := {lit}')
        checks.append((step-previous,f's{j}'))
        previous=step
    definitions.append(f'end {ns}\n')
    if n >= 300000 or group_size is not None:
        group_size = group_size or max(2, 4000000//n)
        point_groups = build_points(name, ns, definitions[1:-1], group_size)
    else:
        compile_source(name+'Points','\n'.join(definitions))
        point_groups = []
    imports=[]
    for i in range(0,len(checks),2):
        batch=f'{name}Batch{i//2}'
        if point_groups:
            last = min(i+2, len(checks))
            dependencies = point_groups[i//group_size:last//group_size+1]
            header = '\n'.join(f'import {module}' for module in dependencies)
        else:
            header = f'import {name}Points'
        body=[f'{header}\n\nnamespace {ns}\n']
        for j,(count,theorem) in enumerate(checks[i:i+2],i+1):
            body.append('set_option maxRecDepth 16384 in\nset_option maxHeartbeats 30000000 in\n'+f'theorem {theorem} : ProthCheckpoint.run {k} {n} {count} p{j-1} = p{j} := by decide +kernel\n')
        body.append(f'end {ns}\n');compile_source(batch,'\n'.join(body),1100)
        imports.append(f'import {batch}')
    count, proof = compose(checks,k,n)
    assert count==n-1
    text='\n'.join(imports)+f'\n\nnamespace {ns}\n\ntheorem valid : ProthFold.Valid ({k}, {n}) := by\n  apply ProthCheckpoint.valid_of_run (by decide) (by decide) (by decide +kernel)\n  exact {proof}\n\nend {ns}\n#print axioms {ns}.valid\n'
    compile_source(name,text)
    print(f'Kernel checked k={k}, n={n}, {len(checks)} segments.',flush=True)

if __name__=='__main__':
    args=argparse.ArgumentParser();args.add_argument('pairs',nargs='+',help='pairs k,n');options=args.parse_args()
    for item in options.pairs:
        k,n=map(int,item.split(','));verify_row(k,n)
