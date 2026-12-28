#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/full-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" Fidelity -- Gap.force Gap.near Gap.example_family Independent.maximum_gap Gap.dim_span Gap.aug Gap.linear_iff Gap.simple Gap.basis_span Gap.rank_eq Gap.rank_whole Gap.population Gap.small_flat Gap.basis_size Gap.fixed_order Gap.chosen Gap.attained Gap.ceiling Gap.score_insert Gap.containing Gap.forget Gap.no_earlier Gap.pair_early Gap.plain_count Gap.cover_count Gap.obstruction Gap.sum_low Gap.low_line Gap.turn Gap.blank_line Gap.extend Gap.small_cover Gap.greedy Gap.economical Gap.totals_span Gap.totals_rank Gap.first_bound Gap.decays Gap.discount Gap.compare Gap.digit_count Gap.bad_count Gap.split > "$file"
sha256sum "$file"
python3 traceExport.py "$file"
bash nanoda.sh "$file"
