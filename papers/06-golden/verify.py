"""Run both finite parts of the proof, then an independent small-shift check."""
import sys
from pathlib import Path
import subprocess

if __name__ == "__main__":
    directory = Path(__file__).resolve().parent
    for program in ("grid.py", "periods.py", "blocks.py"):
        p = subprocess.run([sys.executable, program], cwd=directory,
                           text=True, stdout=subprocess.PIPE, check=True)
        print(program, flush=True)
        print("\n".join(p.stdout.strip().splitlines()[-(2 if program=="blocks.py" else 1):]))
