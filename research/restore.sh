#!/usr/bin/env bash
set -euo pipefail
umask 077
if [[ $# != 1 ]]; then
  echo 'Usage: bash research/restore.sh /new/output/directory' >&2
  exit 2
fi
output=$(realpath -m -- "$1")
base=$(cd "$(dirname "$0")" && pwd -P)
cd "$base"
case "$output/" in
  "$(dirname "$base")/"*) echo 'Choose a location outside the checkout' >&2; exit 2;;
esac
[[ ! -e "$output" && ! -L "$output" ]] || { echo 'Choose a new directory' >&2; exit 2; }
sha256sum --check --quiet archive/SHA256SUMS
parent=$(dirname "$output")
mkdir -p "$parent"
scratch=$(mktemp -d "$parent/.restore.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
tar -xzf archive/checkpoints.tar.gz -C "$scratch"
cat archive/traces.tar.zst.00 archive/traces.tar.zst.01 > "$scratch/backup/bulk/SAT.tar.zst"
cd "$scratch/backup"
sha256sum --check --quiet SHA256SUMS
tar --zstd -xf bulk/SAT.tar.zst
sha256sum --check --quiet bulk/SAT-SHA256SUMS
cd "$scratch"
mv -T backup "$output"
echo "Verified and restored. Start with $output/HANDOFF.md"
