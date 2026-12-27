#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# Limit the number of independent, memory-intensive Lean jobs.
export LEAN_NUM_THREADS=2
lake build L.Compact L.Integral L.Bessel
lake build L.Drift L.Addition L.Convolution
lake build L.Transform L.Chart L.Double
lake build L.Reduction L.SpectralTrace
lake build L.Moments L.Layer L.Slice
lake build L.Density L.ArcRoot L.Partner
lake build L.Swing L.Tube L.CapTrace
lake build L.Assemble L.Lift L.Gradient
lake build L.Engine
lake build L.Borders L.WideParity
lake build L.WideProof L.PeakEngine
batch=()
for f in L/Field[0-9][0-9].lean L/Bank[0-9][0-9].lean; do
  mod=${f%.lean}
  batch+=("${mod/\//.}")
  if ((${#batch[@]} == 3)); then
    lake build "${batch[@]}"
    batch=()
  fi
done
if ((${#batch[@]})); then lake build "${batch[@]}"; fi
lake build Laguerre
