"""Replay the Sierpiński witness table with the pinned Lean kernel."""

import argparse
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

BASE_SHA256 = 'e1038f31e3a0cad4c37d031a426e857dc43e6bda7976c54eec0b414810a7425e'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def check_module(lean, module, directory, output, env):
    command = [lean, '-j', '1', '-o', str(output / (module + '.olean')), module + '.lean']
    if module in {'ExtendedPrimeTable', 'PublishedWitnessCSV'}:
        command.insert(1, '-DElab.async=false')
    result = subprocess.run(command, cwd=directory, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode or 'sorryAx' in result.stdout or 'error:' in result.stdout:
        raise SystemExit(f'{module} failed\n{result.stdout}')
    return result.stdout


def base_sources(archive, destination, modules):
    if sha256(archive.read_bytes()).hexdigest() != BASE_SHA256:
        raise SystemExit('Base archive differs from the published certificate release.')
    with ZipFile(archive) as zipped:
        names = zipped.read('modules.txt').decode().splitlines()
        if modules[:len(names)] != names:
            raise SystemExit('Base module order differs from the published release.')
        for name in names:
            if not re.fullmatch(r'[A-Za-z0-9_]+', name):
                raise SystemExit('Invalid Lean module name.')
            (destination / (name + '.lean')).write_bytes(zipped.read('lean/' + name + '.lean'))


def audit(report, name):
    match = re.search(re.escape("'" + name + "' depends on axioms: ") + r'\[([^\]]*)\]', report)
    if match is None or not set(match.group(1).split(', ')) <= ALLOWED_AXIOMS:
        raise SystemExit(f'Missing or unexpected axiom report for {name}.')



def check_csv(lean, source, expected_count, directory, output, env):
    with source.open(newline='') as fp:
        table = csv.DictReader(fp)
        if table.fieldnames != ['k', 'n', 'base']:
            raise SystemExit('Unexpected witness CSV columns.')
        records = [(int(row['k']), int(row['n']), int(row['base'])) for row in table]
    if (len(records) != expected_count or len({k for k, _, _ in records}) != expected_count
            or any(k < 1 or n < 1 or base != 3 for k, n, base in records)):
        raise SystemExit('Witness CSV does not contain the expected distinct base-three rows.')
    literal = '[' + ', '.join(f'({k}, {n})' for k, n, _ in records) + ']'
    proof = '''import ExtendedPrimeTable

namespace PublishedWitnessCSV
def rows : List (Nat × Nat) := ROWS
private theorem listed :
    rows.all (fun p => ProthFold.Extension.rows.contains p) = true := by decide +kernel
theorem complete :
    ProthFold.Extension.rows.all (fun p => rows.contains p) = true := by decide +kernel
theorem primeFromCSV : ∀ r ∈ rows, (r.1*2^r.2+1).Prime := by
  intro r hr
  apply ProthFold.Extension.allPrimes r
  simpa using List.all_eq_true.mp listed r hr
end PublishedWitnessCSV
#print axioms PublishedWitnessCSV.primeFromCSV
'''
    (directory / 'PublishedWitnessCSV.lean').write_text(proof.replace('ROWS', literal))
    report = check_module(lean, 'PublishedWitnessCSV', directory, output, env)
    audit(report, 'PublishedWitnessCSV.primeFromCSV')
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--base-archive', type=Path,
                        help='original public certificate ZIP, when using the smaller GitHub edition')
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    lean = shutil.which('lean')
    if not lean or not re.search(r'\bversion 4\.33\.1\b', subprocess.check_output([lean, '--version'], text=True)):
        raise SystemExit('Use the project’s Lean 4.33.1 toolchain.')
    dependencies = [str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH', '').split(os.pathsep) if p]
    info = json.loads((root / 'extension.json').read_text())
    modules = (root / 'modules.txt').read_text().splitlines()
    with TemporaryDirectory() as temporary:
        work = Path(temporary)
        build = work / 'numeric-objects'
        build.mkdir()
        sources = work / 'base-sources'
        sources.mkdir()
        if args.base_archive:
            base_sources(args.base_archive, sources, modules)
        env = dict(os.environ, LEAN=lean, LEAN_PATH=os.pathsep.join([str(build), *dependencies]),
                   LEAN_NUM_THREADS='1')
        for i, name in enumerate(modules, 1):
            directory = root / 'lean' if (root / 'lean' / (name + '.lean')).is_file() else sources
            if not (directory / (name + '.lean')).is_file():
                raise SystemExit(f'Missing {name}.lean. Supply --base-archive for the GitHub edition.')
            report = check_module(lean, name, directory, build, env)
            if i % 100 == 0:
                print(f'{i} of {len(modules)} base modules checked', flush=True)
            if name == 'PublicPrimeTable':
                audit(report, 'ProthFold.allVerifiedPrimes')
        for name in ('extend_prime_table.py', 'CheckpointGenerator.lean'):
            shutil.copyfile(root / name, work / name)
        subprocess.run([sys.executable, str(work / 'extend_prime_table.py'), *info['pairs']], env=env, check=True)
        extra = work / 'prime-extension'
        checksums = {p.name: sha256(p.read_bytes()).hexdigest() for p in extra.glob('*.lean')}
        digest = sha256(json.dumps(checksums, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
        if digest != info['generated_sources_sha256']:
            raise SystemExit('The generated proof sources differ from the checked release.')
        env['LEAN_PATH'] = os.pathsep.join([str(extra), env['LEAN_PATH']])
        report = check_module(lean, 'ExtendedPrimeTable', root / 'lean', build, env)
        for theorem in ('allPrimes', 'all156_of_remaining'):
            audit(report, 'ProthFold.Extension.' + theorem)
        print(report, end='')
        print(check_csv(lean, root / 'witnesses.csv', info['total'], work, build, env), end='')
        print(f"Verified {info['total']} distinct prime witnesses. {156-info['total']} coefficients remain.")


if __name__ == '__main__':
    main()
