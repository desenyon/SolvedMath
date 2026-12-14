#!/usr/bin/env python3
"""Run the published calculations and rebuild the papers in build/."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from difflib import unified_diff
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def compile_pdf(paper, dest):
    """Run three passes in a fresh directory so old labels cannot mask errors."""
    with tempfile.TemporaryDirectory(dir=dest) as tmp:
        for run in range(1, 4):
            with (dest / f"pass{run}.txt").open("w") as out:
                subprocess.run(
                    ["pdflatex", "-no-shell-escape", "-halt-on-error",
                     "-interaction=nonstopmode", "-output-directory=" + tmp, "main.tex"],
                    cwd=paper, stdout=out, stderr=subprocess.STDOUT, check=True)
        log = (Path(tmp) / "main.log").read_text(errors="replace")
        (dest / "main.log").write_text(log)
        issues = ("Warning:", "Overfull", "Underfull", "Missing character:", "Rerun to get")
        if any(word in log for word in issues):
            raise RuntimeError(f"Typesetting issue in {paper.name}. See {dest}/main.log")
        (Path(tmp) / "main.pdf").replace(dest / "main.pdf")


def check(paper, dest):
    files = ["verify.py"]
    if paper.name == "00-gaps":
        files = ["anc/verify_sequences.py", "anc/verify_frequencies.py", "anc/verify_words.py"]
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", PYTHONUTF8="1")
    env.pop("PYTHONOPTIMIZE", None)
    output = dest / "verification.txt"
    with output.open("w", encoding="utf-8") as out:
        for path in files:
            subprocess.run([sys.executable, path], cwd=paper, env=env,
                           stdout=out, stderr=subprocess.STDOUT, check=True)
    expected = (paper / "verification.txt").read_text(encoding="utf-8").splitlines()
    actual = output.read_text(encoding="utf-8").splitlines()
    if expected != actual:
        diff = "\n".join(unified_diff(expected, actual, "published", "reproduced", lineterm=""))
        raise RuntimeError(f"{paper.name} produced different output.\n{diff}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", choices=("check", "pdf", "all"), default="check", nargs="?")
    parser.add_argument("--only", type=int, choices=range(10), help="a single paper, 0 to 9")
    parser.add_argument("--jobs", type=int, default=2, help="number of parallel workers")
    args = parser.parse_args()
    if not __debug__ or args.jobs < 1:
        parser.error("Use a positive worker count and keep Python assertions enabled.")
    selected = range(10) if args.only is None else [args.only]
    papers = []
    for number in selected:
        matches = list((ROOT / "papers").glob(f"{number:02d}-*/main.tex"))
        if len(matches) != 1:
            raise SystemExit(f"Expected a single paper numbered {number:02d}.")
        papers.append(matches[0].parent)

    def run(paper):
        dest = ROOT / "build" / paper.name
        dest.mkdir(parents=True, exist_ok=True)
        if args.task in ("pdf", "all"):
            compile_pdf(paper, dest)
        if args.task in ("check", "all"):
            check(paper, dest)
        print(f"{paper.name} passed ({args.task})", flush=True)

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(run, papers))


if __name__ == "__main__":
    main()
