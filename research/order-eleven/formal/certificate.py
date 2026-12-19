"""Reconstruct the Lean instructions and independently check the RUP trace."""
from pathlib import Path
from hashlib import sha256
import argparse
import lzma
import subprocess
import sys
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root.parent))
import verify
import trim
import encode


def check_digest(data, expected):
    digest = sha256(data).hexdigest()
    if digest != expected:
        raise ValueError(f'Unexpected SHA-256 {digest}')
    print('Verified SHA-256', digest, flush=True)


def run():
    parser = argparse.ArgumentParser()
    parser.add_argument('--rediscover', action='store_true',
                        help='also generate a fresh proof with CaDiCaL 2.1.2')
    parser.add_argument('--output', type=Path, help='write the instructions to this file')
    args = parser.parse_args()
    graph = verify.instance()
    data = lzma.decompress((root / 'reduced.lrat.xz').read_bytes())
    check_digest(data, 'b619a501135ac9ae3cb3658ef8d2865594053551ff7d99f6bc001828b06ac85d')
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        proof = d / 'certificate.lrat'
        proof.write_bytes(data)
        verify.check(graph, proof)
        path = args.output or d / 'instructions.txt'
        encode.encode(proof, graph, path)
        check_digest(path.read_bytes(), 'f7923d09761e18ec183bcdb9d91e4614efb9ce0a600d341d4f03e18e9887b695')
        if args.rediscover:
            cnf = d / 'graph.cnf'
            fresh = d / 'fresh.lrat'
            target = d / 'live.lrat'
            verify.emit(graph, cnf)
            command = ['cadical', '--lrat', '--no-binary', '--stabilizeonly', '-q',
                       str(cnf), str(fresh)]
            result = subprocess.run(command)
            if result.returncode != 20:
                raise RuntimeError(f'Unexpected solver status {result.returncode}')
            trim.trim(graph, fresh, target)
            if data != target.read_bytes():
                raise RuntimeError('Different trace. Check solver version and platform.')
            print('Regenerated the reduced trace byte for byte.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use Python with assertions enabled')
    run()
