#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/full-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" Lefschetz -- Nakano.hermitian_kernel Nakano.trivial_kernel Nakano.answer Nakano.coordinate Nakano.reconstruct Nakano.nonsingular Nakano.diag_top Nakano.disc_tr Nakano.disc_det Nakano.disc_left Nakano.disc_right Nakano.disc_congr Nakano.disc_scale Nakano.disc_update Nakano.slot_eq Nakano.slot_self Nakano.cost_nonneg Nakano.hollow Nakano.symm Nakano.less Nakano.dominance Nakano.remove Nakano.double Nakano.average Nakano.quadratic Nakano.strict Nakano.off Nakano.nonsing Nakano.switch Nakano.top_star Nakano.top_swap Nakano.top_act Nakano.top_fac Nakano.lef_apply Nakano.lef_kernel Nakano.star_kernel Nakano.act_kernel Nakano.first Nakano.last Nakano.transform Nakano.schur Nakano.spectral Nakano.det_act Nakano.unit_det Nakano.act_act Nakano.normalize Nakano.twoDiff Nakano.test Nakano.product Nakano.diagonal_zero > "$file"
lake check --paranoid --from-export "$file"
