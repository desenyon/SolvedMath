module
public import N.Ratio

@[expose] public section
noncomputable section
namespace Binary
open Module Set
open scoped Classical

abbrev Seven := Space 7

theorem seven_rank : ((geom Seven).eRk (geom Seven).E).toNat = 7 := by
  rw [rank_eq (Subset.rfl),span_ground,finrank_top,dimension]

theorem seven_card : (geom Seven).E.ncard = 127 := by
  have b := point_count Seven
  rw [dimension] at b
  omega

theorem seven_density : Density (geom Seven) 21 := by
  intro S h w
  let j := ((geom Seven).eRk S).toNat
  have a : S.ncard ≤ 127 := (Set.ncard_le_ncard h).trans_eq seven_card
  have b : S.ncard + 1 ≤ 2^j := subset_size h
  change 2 ≤ j at w
  change S.ncard ≤ 1 + 21 * (j-1)
  by_cases y : j ≤ 6
  · have p : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases p with p|p|p|p|p <;> rw [p] at b ⊢ <;> omega
  omega

theorem inc_pow {a b : ℕ} (h : a ≤ b) : 2^a+b ≤ 2^b+a := by
  induction b,h using Nat.le_induction with
  | base => exact le_rfl
  | succ b h ih =>
    have t : 0 < 2^b := by positivity
    rw [pow_succ]
    omega

theorem reduce_one {k a b : ℕ} (small : 2^(b-1) ≤ a)
    (u : ∀ U ⊆ (geom Seven).E, U.ncard ≤ a-b → Layers (geom Seven) U k) :
    ∀ S ⊆ (geom Seven).E, S.ncard ≤ a → Layers (geom Seven) S (k+1) := by
  intro S h y
  obtain ⟨I,g⟩ := (geom Seven).exists_isBasis S h
  apply extend g.indep
  apply u _ (fun _ z => h z.1)
  have e := step_card g
  have z := Set.ncard_sdiff_add_ncard_of_subset g.subset
  by_cases v : b ≤ I.ncard
  · omega

  have m := inc_pow (show I.ncard ≤ b-1 by omega)
  omega

theorem seven_layers : Layers (geom Seven) (geom Seven).E 22 := by
  suffices ∀ S ⊆ (geom Seven).E, S.ncard ≤ 127 → Layers (geom Seven) S 22 from
    this _ Subset.rfl seven_card.le
  apply reduce_one (b:=7) (by decide)
  apply reduce_one (b:=7) (by decide)
  apply reduce_one (b:=7) (by decide)
  apply reduce_one (b:=7) (by decide)
  apply reduce_one (b:=7) (by decide)
  apply reduce_one (b:=7) (by decide)
  apply reduce_one (b:=7) (by decide)
  apply reduce_one (b:=7) (by decide)
  apply reduce_one (b:=7) (by decide)
  apply reduce_one (b:=7) (by decide)
  apply reduce_one (b:=6) (by decide)
  apply reduce_one (b:=6) (by decide)
  apply reduce_one (b:=6) (by decide)
  apply reduce_one (b:=6) (by decide)
  apply reduce_one (b:=6) (by decide)
  apply reduce_one (b:=5) (by decide)
  apply reduce_one (b:=5) (by decide)
  apply reduce_one (b:=5) (by decide)
  apply reduce_one (b:=4) (by decide)
  apply reduce_one (b:=4) (by decide)
  apply reduce_one (b:=3) (by decide)

  exact fun _ h e => clear_small h 1 e

theorem seven_lower {k : ℕ} (h : OrderedCover (geom Seven) k) : 25 ≤ k := by
  have r := profile h (by decide : 2 < 7)
  rw [show vol 7 2 = 29 by decide] at r
  omega
