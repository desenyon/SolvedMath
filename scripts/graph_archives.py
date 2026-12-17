"""Build or check the self-contained source archives for graph manuscripts."""
import argparse
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
PAPERS = ("10-stars", "11-double-stars", "13-four-star")


def files(directory):
    for path in (ROOT / directory).rglob("*"):
        rel = path.relative_to(ROOT)
        if any(part.startswith(".") or part == "__pycache__" for part in rel.parts):
            continue
        if path.is_file() and path.suffix in {
            ".lean", ".md", ".sh", ".toml", ".json", ".txt", ".tsv",
            ".py", ".cpp", ".tex", "",
        }:
            yield rel


def write_or_check(paper, shared, check):
    directory = Path("papers") / paper
    output = ROOT / directory / "source.zip"
    paths = sorted(shared.union(files(directory)))
    if not check:
        with ZipFile(output, "w") as archive:
            for path in paths:
                entry = ZipInfo(path.as_posix())
                entry.create_system = 3
                entry.external_attr = (0o100755 if path.suffix == ".sh" else 0o100644) << 16
                archive.writestr(entry, (ROOT / path).read_bytes(), ZIP_DEFLATED, 9)
    with ZipFile(output) as archive:
        if archive.namelist() != [p.as_posix() for p in paths]:
            raise SystemExit(f"Unexpected file list in {output}")
        for path in paths:
            if archive.read(path.as_posix()) != (ROOT / path).read_bytes():
                raise SystemExit(f"Stale archive entry in {paper}: {path}")
    print(f"{paper}: checked {len(paths)} source files")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without rebuilding")
    args = parser.parse_args()
    shared = set(files("verified"))
    # These independent tests are called by verified/check-calculations.sh.
    shared.update(map(Path, (
        "papers/11-double-stars/checks/sanity.py", "papers/11-double-stars/sanity.txt",
        "papers/13-four-star/check.py", "papers/13-four-star/verification.txt",
    )))
    for paper in PAPERS:
        write_or_check(paper, shared, args.check)


if __name__ == "__main__":
    main()
