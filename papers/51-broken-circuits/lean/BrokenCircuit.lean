module
public import N.Exist

@[expose] public section
noncomputable section
namespace Binary
open Set Module
open scoped Classical

variable {V : Type}

def bcdec (M : Matroid V) := sInf {k | OrderedCover M k}
def rbcdec (M : Matroid V) (B : Set V) := sInf {k | RootedCover M B k}
def dec (M : Matroid V) := sInf {k | Layers M M.E k}
def density (M : Matroid V) := sInf {k | Density M k}

theorem geom_simple (d : ℕ) : PairwiseIndependent (geom (Space d)) :=
  fun _ hx _ hy => simple hx hy

theorem attained (d : ℕ) :
    OrderedCover (geom (Space d)) (bcdec (geom (Space d))) := by
  obtain ⟨k,h⟩ := rooted_exists (geom_simple d) ∅
  exact Nat.sInf_mem (s:={i | OrderedCover (geom (Space d)) i}) ⟨k,forget h⟩

theorem rooted_ge (d : ℕ) (B : Set (Space d)) :
    bcdec (geom (Space d)) ≤ rbcdec (geom (Space d)) B := by
  have h : RootedCover (geom (Space d)) B (rbcdec (geom (Space d)) B) :=
    Nat.sInf_mem (s:={k | RootedCover (geom (Space d)) B k}) (rooted_exists (geom_simple d) B)
  exact Nat.sInf_le (s:={k | OrderedCover (geom (Space d)) k}) (forget h)

theorem compare {p d : ℕ} (h : Density (geom (Space d)) p) (g : 0 < p)
    (a : Layers (geom (Space d)) (geom (Space d)).E (p-1)) :
    max (density (geom (Space d))) (dec (geom (Space d)) + 1) ≤ p := by
  have u : dec (geom (Space d)) ≤ p-1 :=
    Nat.sInf_le (s:={k | Layers (geom (Space d)) (geom (Space d)).E k}) a
  exact max_le (Nat.sInf_le (s:={k | Density (geom (Space d)) k}) h) (by omega)

theorem exact_density : density (geom Seven) = 21 := by
  have h : Density (geom Seven) (density (geom Seven)) :=
    Nat.sInf_mem (s:={k | Density (geom Seven) k}) ⟨21,seven_density⟩
  have q := h _ Subset.rfl (seven_rank.symm ▸ (by decide : 2 ≤ 7))
  rw [seven_card,seven_rank] at q
  exact le_antisymm (Nat.sInf_le (s:={k | Density (geom Seven) k}) seven_density) (by omega)

theorem separation :
    PairwiseIndependent (geom Seven) ∧ (geom Seven).eRank.toNat = 7 ∧
    (geom Seven).E.ncard = 127 ∧ density (geom Seven) = 21 ∧ dec (geom Seven) ≤ 22 ∧
    25 ≤ bcdec (geom Seven) ∧ density (geom Seven) < bcdec (geom Seven) ∧
    ∀ B, (geom Seven).IsBase B →
      max (density (geom Seven)) (dec (geom Seven)+1) < rbcdec (geom Seven) B := by
  have e := exact_density
  have a : dec (geom Seven) ≤ 22 :=
    Nat.sInf_le (s:={k | Layers (geom Seven) (geom Seven).E k}) seven_layers
  have b := seven_lower (attained 7)
  change 25 ≤ bcdec (geom Seven) at b
  refine ⟨geom_simple 7,by rw [← Matroid.eRk_ground];exact seven_rank,seven_card,
    e,a,b,by omega,fun B _ => ?_⟩
  exact lt_of_lt_of_le (by omega : max (density (geom Seven)) (dec (geom Seven)+1) <
    bcdec (geom Seven)) (rooted_ge 7 B)

theorem gap {d m : ℕ} (a : 2 ≤ m) (h : 4*m^3 ≤ d) :
    2*(m-1)^2*max (density (geom (Space d))) (dec (geom (Space d))+1)
    ≤ (m+1)^2*bcdec (geom (Space d)) := by
  have z := from_size a h
  obtain ⟨q,r⟩ := upper z.below
  have w := compare q (by unfold budget; exact Nat.succ_pos _) r
  exact (Nat.mul_le_mul_left _ w).trans (ratio z (attained d))

theorem near_double {d r : ℕ} (a : 1 ≤ r) (h : 2048*r^3 ≤ d) :
    (2*r-1)*max (density (geom (Space d))) (dec (geom (Space d))+1)
    ≤ r*bcdec (geom (Space d)) := by
  have t := gap (m:=8*r) (by omega) (by rwa [show 4*(8*r)^3 = 2048*r^3 by ring] : 4*(8*r)^3 ≤ d)
  have w : (2*r-1)*(8*r+1)^2 ≤ r*(2*(8*r-1)^2) := by
    have e : (2*r-1)*(8*r+1)^2 + (16*r+1) = r*(2*(8*r-1)^2) := by
      zify [show 1 ≤ 2*r by omega,show 1 ≤ 8*r by omega]
      ring
    omega
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (8*r+1)^2)
  rw [← mul_assoc,mul_comm _ (2*r-1)]
  exact (Nat.mul_le_mul_right _ w).trans (by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left r t).trans_eq (by ring))
