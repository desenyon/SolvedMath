#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/full-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" Fidelity -- DM.two DM.aloneM DM.aloneN DM.common DM.together DM.negative Independent.coincide Independent.counterexample DM.first_order DM.left DM.right DM.even DM.odd DM.card_left DM.card_even DM.sizeM DM.sizeN DM.tight DM.no_cover DM.bit_add DM.insert_bit DM.delete_bit DM.change_set DM.edge_sound DM.scan_sound DM.mem_vertices DM.catalogue DM.Matching.flip DM.order_of_match DM.components DM.ordered_matching DM.invol DM.distinct DM.trans_swap DM.pair_order DM.test DM.bound DM.complement_code DM.obstruction DM.certifies DM.audit00 DM.audit01 DM.audit02 DM.audit03 DM.audit04 DM.audit05 DM.audit06 DM.audit07 DM.audit08 DM.audit09 DM.audit10 DM.audit11 DM.audit12 DM.audit13 DM.audit14 DM.audit15 DM.audit16 DM.audit17 DM.audit18 DM.audit19 DM.audit20 DM.audit21 DM.audit22 DM.audit23 DM.audit24 DM.audit25 DM.audit26 DM.audit27 DM.audit28 DM.audit29 DM.audit30 DM.audit31 > "$file"
sha256sum "$file"
python3 traceExport.py "$file"
bash nanoda.sh "$file"
