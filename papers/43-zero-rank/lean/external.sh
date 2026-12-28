#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/full-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" Fidelity -- Vanish.realize Vanish.one_gap Vanish.threshold Vanish.nonsingular Independent.rows Independent.exact_rank Independent.sharp Vanish.cut_exists Vanish.cut_anchor Vanish.shift_apply Vanish.chosen_turn Vanish.last_chosen Vanish.recover Vanish.successor_inj Vanish.turn_entry Vanish.turn_weight Vanish.zero_perm Vanish.wrap Vanish.lowerCirc Vanish.productCirc Vanish.rankCirc Vanish.core_binary Vanish.core_symm Vanish.core_rank Vanish.core_regular Vanish.core_inactive Vanish.core_empty Vanish.core_exists Vanish.paste_in Vanish.paste_out Vanish.paste_inj Vanish.paste_onto Vanish.slice_sum Vanish.sign_frame Vanish.step_stair Vanish.stair_unit Vanish.frame_rank Vanish.flipTile Vanish.extendTile Vanish.tiles Vanish.standard Vanish.necessary Vanish.even_per Vanish.minor_bound Vanish.level_bound Vanish.obstruction Vanish.change_phase Vanish.single_phase Vanish.prefix_product Vanish.overall Vanish.nonsingle_phase Vanish.separated Vanish.range_encode Vanish.rank_blank Vanish.rank_regular Vanish.singleton_inj Vanish.shift_eq Vanish.move_inj Vanish.base_turn Vanish.relabel Vanish.tail_size Vanish.select_slots Vanish.achieve Vanish.val_step Vanish.complement Vanish.strict_val Vanish.val_power Vanish.val_above Vanish.admissible_power Vanish.fact_dvd > "$file"
sha256sum "$file"
python3 traceExport.py "$file"
bash nanoda.sh "$file"
