#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/full-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" Fidelity -- Binary.geom_simple Binary.attained Binary.rooted_ge Binary.compare Binary.exact_density Binary.separation Binary.gap Binary.near_double Independent.broken_circuit Binary.dim_span Binary.aug Binary.ground Binary.linear_iff Binary.two_values Binary.simple Binary.basis_span Binary.rank_eq Binary.span_ground Binary.full_span Binary.full_card Binary.dimension Binary.binary_card Binary.subset_size Binary.point_count Binary.plain_count Binary.cover_count Binary.size_bound Binary.score_insert Binary.containing Binary.rooted_exists Binary.forget Binary.witness Binary.triangular Binary.front_size Binary.extend Binary.step_card Binary.clear_small Binary.greedy Binary.pascal_sum Binary.variance Binary.tail_count Binary.front_sub Binary.left_count Binary.no_earlier Binary.coord_self Binary.coord_hit Binary.mon_mem Binary.poly_mono Binary.mon_step Binary.mul_linear Binary.mul_factor Binary.flat_poly Binary.poly_dim Binary.size_eq Binary.profile Binary.low_tail Binary.necessary Binary.ratio Binary.seven_rank Binary.seven_card Binary.seven_density Binary.inc_pow Binary.reduce_one Binary.seven_layers Binary.seven_lower Binary.upper Binary.pow_large Binary.from_size Binary.Range.eight Binary.Range.below Binary.Range.quad Binary.budget_size > "$file"
sha256sum "$file"
python3 traceExport.py "$file"
bash nanoda.sh "$file"
