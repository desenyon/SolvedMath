module
public import E.Groups

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical
variable {F I J : Type} [Field F] [Fintype F] [Fintype I] [DecidableEq I]
    [Fintype J] (M : Mix F) (W : AddSubgroup F) (p : I → Dist F)
    (g : (I → F) → J → F) (v : I → J → F)

def Mix.width (d : ℝ) := M.bound (d/2) + ⌈1 / (d/2)⌉₊ ^ (Fintype.card M.D)

def Small (W : AddSubgroup F) (g : (I → F) → J → F) (x : I → F) := ∀ j, g x j ∈ W

def LinearSteps (g : (I → F) → J → F) (v : I → J → F) :=
  ∀ i x a b j, g (update x i (a+b)) j = g (update x i a) j + b * v i j

theorem compress (hp : ∀ i, Allowed M (p i)) (step : LinearSteps g v)
    {d : ℝ} (hd : 0 < d) (large : d ≤ pr (joint p) (Small W g)) :
    ∃ (C : Type) (_ : Fintype C), Fintype.card C ≤ M.width d ∧
      ∃ f : I → C, ∀ i j, f i = f j → ∀ l, v i l - v j l ∈ pre M W := by
  let y (x : I → F) (j : J) := tag W (g x j)
  let P := mass (joint p) y
  have high : d ≤ P 0 := by
    apply large.trans
    apply pr_mono
    intro x h
    exact funext fun j => (tag_zero W _).mpr (h j)
  let G := regular M p y (d/2)
  let B := univ \ G
  have hb : B.card ≤ M.bound (d/2) := by
    have w := many_regular M p y (half_pos hd)
    rw [show B.card = Fintype.card I - G.card by
      rw [show B = univ \ G by rfl,card_sdiff_of_subset (subset_univ _),card_univ]]
    exact Nat.sub_le_iff_le_add.mpr (by rw [add_comm];exact w)
  let T := univ.filter fun z => d/2 ≤ P z
  have ht : T.card ≤ ⌈1 / (d/2)⌉₊ := by
    have u : (T.card:ℝ) * (d/2) ≤ 1 := calc
      _ = ∑ _ ∈ T, d/2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ z ∈ T, P z := sum_le_sum fun z hz => (mem_filter.mp hz).2
      _ ≤ ∑ z, P z := sum_le_univ_sum_of_nonneg fun _ => pr_nonneg _ _
      _ = 1 := pr_label _ _
    exact Nat.cast_le (α:=ℝ) |>.mp (((le_div_iff₀ (half_pos hd)).mpr u).trans (Nat.le_ceil _))
  let s (i : I) (b : M.D) (j : J) := tag W (b.val * v i j)
  have hs (i : I) (hi : i ∈ G) (b : M.D) : s i b ∈ T := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have k := smooth M p y hp (half_pos hd) hi b.property (s i b) (by
      intro x a
      funext j
      simp only [y,s,Pi.add_apply,step i x a b.val j,tag_add]) 0
    rw [zero_add] at k
    change |P (s i b) - P 0| ≤ d/2 at k
    linarith [(abs_le.mp k).1]
  let f (i : I) : B ⊕ (M.D → T) :=
    if hi : i ∈ G then Sum.inr (fun b => ⟨s i b,hs i hi b⟩)
    else Sum.inl ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩
  refine ⟨_,inferInstance,?_,f,?_⟩
  · rw [Fintype.card_sum,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe]
    exact Nat.add_le_add hb (Nat.pow_le_pow_left ht _)
  intro i j h l
  by_cases hi : i ∈ G <;> by_cases hj : j ∈ G <;> simp [f,hi,hj] at h
  · intro b hb'
    rw [mul_sub,← tag_eq]
    have a := congrArg Subtype.val (congrFun h ⟨b,hb'⟩)
    exact congrFun a l
  rw [h,sub_self]
  exact zero_mem _

theorem dual_compress [Nonempty I] (hp : ∀ i, Allowed M (p i)) (step : LinearSteps g v)
    {d : ℝ} (hd : 0 < d) (large : d ≤ pr (joint p) (Small W g))
    (hj : Fintype.card F ^ M.width d < Fintype.card J) :
    ∃ j k, j ≠ k ∧ ∀ i, v i j - v i k ∈ pre M W := by
  obtain ⟨C,_,hC,f,hf⟩ := compress M W p g v hp step hd large
  let r (j : J) (c : C) := v (invFun f c) j
  have w : Fintype.card (C → F) < Fintype.card J := by
    rw [Fintype.card_fun]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right Fintype.card_pos hC) hj
  obtain ⟨j,k,h,h'⟩ := Fintype.exists_ne_map_eq_of_card_lt r w
  refine ⟨j,k,h,fun i => ?_⟩
  have u := hf _ _ (invFun_eq (f:=f) ⟨i,rfl⟩)
  have b : v (invFun f (f i)) j = v (invFun f (f i)) k := congrFun h' (f i)
  have t := (pre M W).sub_mem (u k) (u j)
  rw [b,sub_sub_sub_cancel_left] at t
  exact t
