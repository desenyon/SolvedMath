"""Regenerate the 41 formulas and independently check DRAT proofs of UNSAT.

Use --reuse DIR to check existing binary proofs, or --save DIR to keep new ones.
Requires python3, drat-trim, and (unless reusing proofs) cadical.
"""
import argparse
import csv
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def sha256(path):
    digest = hashlib.sha256()
    with path.open('rb') as f:
        for buf in iter(lambda: f.read(1024**2), b''):
            digest.update(buf)
    return digest.hexdigest()


def check(args, temp):
    with (HERE / 'certificates.tsv').open() as f:
        manifest = {r['instance']: r for r in csv.DictReader(f, delimiter='\t')}
    cases = {f'{a}-{i}-{j}-{2*a+1-i-j}' for a in range(2, 6)
             for i in range(2*a+2) for j in range(i, 2*a+2) if 2*a+1-i-j >= j}
    for a in range(2, 6):
        subprocess.run([sys.executable, str(HERE/'instances.py'), str(a), str(temp)], check=True)
    if cases != set(manifest) or cases != {p.stem for p in temp.glob('*.cnf')} or len(cases) != 41:
        raise ValueError('Incomplete or unexpected case list')
    if args.save:
        args.save.mkdir(parents=True, exist_ok=True)
    for name in sorted(cases):
        cnf = temp / (name + '.cnf')
        drat = (args.reuse or args.save or temp) / (name + '.drat')
        row = manifest[name]
        if sha256(cnf) != row['cnf_sha256']:
            raise ValueError(f'{name}: generated CNF differs from recorded input')
        if not args.reuse:
            if drat.exists():
                raise FileExistsError(drat)
            code = subprocess.run(['cadical', '-q', cnf, drat], stdout=subprocess.DEVNULL).returncode
            if code != 20:
                raise ValueError(f'{name}: solver exit code {code}, expected 20')
        same = sha256(drat) == row['drat_sha256']
        result = subprocess.run(['drat-trim', cnf, drat], stdout=subprocess.PIPE, check=True)
        if b's VERIFIED' not in result.stdout.splitlines():
            raise ValueError(f'{name}: checker failed')
        print(name, 'VERIFIED', 'original proof hash' if same else 'alternate proof hash', flush=True)
    print('All 41 DRAT proofs verified.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--reuse', type=Path)
    mode.add_argument('--save', type=Path)
    with tempfile.TemporaryDirectory() as d:
        check(parser.parse_args(), Path(d))
