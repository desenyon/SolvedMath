module
public import M.Price

@[expose] public section
noncomputable section
namespace Modulus.Cert

structure Cell where
  s : ℚ
  q : ℚ
  u : ℚ
  v : ℚ
  left : Six
  right : Six
  x : Anchor
  y : Anchor

namespace Cell
variable (C : Cell)

def cap (B : Band) (l r : ℚ) :=
  max (edgeMax B l C.s C.u C.v C.left) (edgeMax B r C.s C.u C.v C.right)

abbrev Valid (B : Band) (l r : ℚ) :=
  0 < C.q ∧ C.q < 1 ∧ Below C.q C.u ∧ Below (1-C.q) C.v ∧
  Allowed B l C.left ∧ Allowed B r C.right ∧ C.x.Valid ∧ C.y.Valid ∧
  C.x.mu ≤ l ∧ r ≤ C.y.ml ∧ C.cap B l r < C.x.floorPay C.s ∧ C.cap B l r < C.y.floorPay C.s

theorem sound {B : Band} {l r : ℚ} (h : C.Valid B l r) : B.holds l r := by
  obtain ⟨hq,ht,hu,hv,hl,hr,hx,hy,hs,he,hp,hp'⟩ := h
  have ha : B.edge C.s C.q l ≤ (C.cap B l r:ℝ) := by
    apply le_trans (edge_max hl hu hv (s:=C.s))
    exact_mod_cast le_max_left _ _
  have hb : B.edge C.s C.q r ≤ (C.cap B l r:ℝ) := by
    apply le_trans (edge_max hr hu hv (s:=C.s))
    exact_mod_cast le_max_right _ _
  have hc : (C.cap B l r:ℝ) < payment C.x.x C.s :=
    lt_of_lt_of_le (by exact_mod_cast hp) (C.x.price hx C.s)
  have hd : (C.cap B l r:ℝ) < payment C.y.x C.s :=
    lt_of_lt_of_le (by exact_mod_cast hp') (C.y.price hy C.s)
  refine B.slab ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (C.x.pos_x hx) (C.y.pos_x hy)
    ((C.x.slope_box hx).2.trans (by exact_mod_cast hs))
    ((C.y.slope_box hy).1.trans' (by exact_mod_cast he))
    (ha.trans_lt hc) (hb.trans_lt hc) (ha.trans_lt hd) (hb.trans_lt hd)
  · exact_mod_cast hl.1
  · exact_mod_cast hr.2.1
  · unfold Band.offset; exact_mod_cast hl.2.2.1
  · unfold Band.offset; exact_mod_cast hl.2.2.2.1
  · unfold Band.offset; exact_mod_cast hr.2.2.1
  · unfold Band.offset; exact_mod_cast hr.2.2.2.1
  · exact_mod_cast hq
  · exact_mod_cast ht

end Cell
end Modulus.Cert
