"""Recheck the four Sierpiński coefficient theorems with Lean 4.33.1."""
import os
import json
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
MODULES = {
    'SierpinskiFourSieve': [
        'SierpinskiFourSieve.witness_iff', 'SierpinskiFourSieve.refines_original',
        'SierpinskiFourSieve.remaining_classes', 'SierpinskiFourSieve.classes360_67607',
        'SierpinskiFourSieve.count27720_67607',
    ],
    'PrefixFermat': ['PrefixFermat.not_prime'],
    'SierpinskiFourPrefix': ['SierpinskiFourPrefix.all_composite', 'SierpinskiFourPrefix.witness_iff_after'],
}
STAGED_MODULES = {
    'SierpinskiFourSieve': MODULES['SierpinskiFourSieve'],
    'PrefixFermat': MODULES['PrefixFermat'],
    'PrefixFiniteData': ['SierpinskiFourPrefixData.checkedFactors', 'SierpinskiFourPrefixData.coverage'],
    'SierpinskiFourPrefixStaged': MODULES['SierpinskiFourPrefix'],
}
FINAL_MODULES = {
    'SierpinskiFourSieve': MODULES['SierpinskiFourSieve'],
    'PrefixFermat': MODULES['PrefixFermat'],
    'SierpinskiPrefixFinal': MODULES['SierpinskiFourPrefix'],
}


def audit(report, theorem):
    pattern = re.escape("'" + theorem + "'") + r' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])'
    result = re.search(pattern, report)
    if result is None:
        raise ValueError(f'No axiom report for {theorem}.')
    if result[1] and not {part.strip() for part in result[1].split(',')} <= AXIOMS:
        raise ValueError(f'Unexpected axiom in {theorem}.')


def main():
    root = Path(__file__).resolve().parent
    lean = shutil.which('lean')
    if not lean or not re.search(r'\bversion 4\.33\.1\b', subprocess.check_output([lean, '--version'], text=True)):
        raise SystemExit('Use the project’s Lean 4.33.1 toolchain.')
    deps = [str(Path(x).resolve()) for x in os.environ.get('LEAN_PATH', '').split(os.pathsep) if x]
    with TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join([tmp, *deps]))
        work = Path(tmp)
        bundle = root / 'FermatBlocks.json'
        selected = FINAL_MODULES if (root/'SierpinskiPrefixFinal.lean').exists() else STAGED_MODULES if bundle.exists() else MODULES
        order = {}
        for module, theorems in selected.items():
            if module in ('SierpinskiFourPrefixStaged', 'SierpinskiPrefixFinal'):
                blocks = json.loads(bundle.read_text())
                names = list(blocks)
                if names[0] != 'SievePrefixKernel' or not all(re.fullmatch(
                    r'SievePrefix(?:Kernel|Facts|Quick)|PrefixResidues(?:21181|24737|55459|67607)X\d+|'
                    r'PrefixFast(?:Core|(?:Names|Factor|Cover)(?:21181|24737|55459|67607))', name
                ) for name in names):
                    raise ValueError('Unexpected Fermat certificate module name or order.')
                for name, source in blocks.items():
                    (work / (name + '.lean')).write_text(source)
                    order[name] = ['SievePrefixFacts.evidence'] if name in ('SievePrefixFacts','SievePrefixQuick') else []
            shutil.copyfile(root / (module + '.lean'), work / (module + '.lean'))
            order[module] = theorems
        for module, theorems in order.items():
            print(f'Checking {module}', flush=True)
            result = subprocess.run([lean, '-DElab.async=false', '-j', '1', '-o', module+'.olean', module+'.lean'],
                                    env=env, cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode or 'sorryAx' in result.stdout:
                raise SystemExit(result.stdout)
            for theorem in theorems:
                audit(result.stdout, theorem)
            print(result.stdout, end='')
    print('Checked the periodic restrictions and all four sequences through exponent 10,000.')


if __name__ == '__main__':
    main()
