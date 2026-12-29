module
public import P.Sample

@[expose] public section
noncomputable section
namespace Expo.Poisson.Stage
open Real Data Function Finset Equiv
open scoped Classical
variable {G : Stage} {n : ℕ} {w : Fin n → ℝ}

def bulk (H : ℝ) (w : Fin n → ℝ) := univ.filter (fun i => H ≤ w i)
def midRows (H : ℝ) (w : Fin n → ℝ) := univ.filter (fun i => medium H (w i))

theorem bulk_count (H : ℝ) (w : Fin n → ℝ) :
    size (bulk H w) + lightCount H w = size (Fin n) := by
  rw [light_num,as_card,size]
  simp only [bulk,← Nat.cast_add]
  have t := card_filter_add_card_filter_not (s:=univ) (fun i => H ≤ w i)
  simpa only [not_le,card_univ] using congrArg Nat.cast (α:=ℕ) (β:=ℝ) t

theorem few_mid (H : ℝ) (w : Fin n → ℝ) :
    size (midRows H w) ≤ lightCount H w := by
  rw [as_card,light_num,Nat.cast_le]
  exact card_le_card (fun i a => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2.2⟩)

theorem Active.bulk_wide (a : Active G w) (r : G.Ok) :
    1 ≤ G.D.C*G.D.l*size (bulk (cutoff G.D) w) := by
  linarith only [r.ep,mul_le_mul_of_nonneg_left a.thick r.r.Cp.le,a.rare r,
    congrArg (fun z => G.D.C*G.D.l*z) (bulk_count (cutoff G.D) w)]

theorem Active.sample (a : Active G w) (r : G.Ok) (tag : ∀ i, w i=1 ∨ 2 ≤ w i) :
    ∃ T, Sample G w T := by
  let H := cutoff G.D
  let l := G.D.l
  let C := G.D.C
  have lp : 0 < l := r.r.lp
  have c : 10^6 ≤ C := r.r.big
  have cp : 0 < C := r.r.Cp
  have t := a.rare r
  change C*l*(8*lightCount H w) ≤ 1 at t
  have b : 1 ≤ C*l*size (bulk H w) := a.bulk_wide r
  by_cases hi : 40 < l*size (Fin n)
  swap
  · refine ⟨bulk H w,b,?_,fun y => (hi y).elim⟩
    intro i g
    have q : H ≤ w i := (mem_filter.mp g).2
    have y : C^2 ≤ H := r.power (by decide)
    have k : 10*C ≤ w i-1 := by nlinarith
    have o : 0 < size (bulk H w) := pos_of_mul_pos_right
      (zero_lt_one.trans_le b) (mul_pos cp lp).le
    rw [div_le_iff₀ o]
    change 10 ≤ l*_*_
    linarith only [b,mul_le_mul_of_nonneg_right k (mul_pos lp o).le]
  let j := ⌈20/l⌉₊
  have j1 : 20 ≤ l*j := by
    rw [mul_comm]
    exact (div_le_iff₀ lp).mp (Nat.le_ceil _)
  have j2 : l*j ≤ 21 := by
    have p : (j:ℝ) < 20/l + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [← sub_lt_iff_lt_add,lt_div_iff₀ lp] at p
    have v : l ≤ 1/1000 := r.r.small
    linarith
  have y : l*lightCount H w ≤ 1 := by
    apply le_of_mul_le_mul_left _ cp
    linarith
  have j3 : (midRows H w).card ≤ j := by
    have t1 := mul_le_mul_of_nonneg_left (few_mid H w) lp.le
    rw [as_card] at t1
    exact_mod_cast (le_of_mul_le_mul_left (t1.trans (by linarith : l*lightCount H w ≤ l*j)) lp)
  let L := univ.filter fun i => 2 ≤ w i
  have j4 : j ≤ L.card := by
    have sub : bulk H w ⊆ L := by
      intro i g
      have u : H ≤ w i := (mem_filter.mp g).2
      have q : C^2 ≤ H := r.power (by decide)
      exact mem_filter.mpr ⟨mem_univ _,by nlinarith⟩
    apply le_trans _ (card_le_card sub)
    have k : (j:ℝ) ≤ size (bulk H w) := by
      apply le_of_mul_le_mul_left _ lp
      linarith only [j2,y,hi,congrArg (l*·) (bulk_count H w)]
    rw [as_card] at k;exact_mod_cast k
  have sub : midRows H w ⊆ L := fun i g =>
    mem_filter.mpr ⟨mem_univ _,(tag i).resolve_left (mem_filter.mp g).2.1⟩
  obtain ⟨T,z,v,q⟩ := exists_subsuperset_card_eq sub j3 j4
  have e : size T = j := (as_card T).trans (by rw [q])
  refine ⟨T,?_,?_,fun _ => ⟨by rw [e];exact j2,fun i g => z (mem_filter.mpr ⟨mem_univ _,g⟩)⟩⟩
  · rw [e]
    change 1 ≤ C*l*j
    linarith only [mul_le_mul_of_nonneg_left j1 cp.le,c]
  intro i g
  have k : 2 ≤ w i := (mem_filter.mp (v g)).2
  have o : 0 < size T := pos_of_mul_pos_right (by rw [e];linarith : 0 < l*size T) lp.le
  rw [div_le_iff₀ o,e]
  change 10 ≤ l*_*_
  linarith only [j1,mul_le_mul_of_nonneg_right k (by linarith : 0 ≤ l*j)]
