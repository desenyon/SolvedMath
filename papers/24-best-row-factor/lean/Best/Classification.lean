module
public import Best.Sharp
public import Best.Homogeneous
public import Best.Padding

@[expose] public section
noncomputable section
namespace Best
open Equiv Real Finset
variable {n k : ℕ}

theorem sharp_cases {a : Fin k → ℝ} [Nonempty (Fin k)] (ha : ∀ t, 0 < a t)
    (h : ¬(3 ≤ k ∧ varied a)) {N : Factor} (hn : Valid N) : R a ≤ N k a := by
  obtain ⟨i⟩ := ‹Nonempty (Fin k)›
  by_cases hu : varied a
  · have hk : ¬3 ≤ k := fun he => h ⟨he,hu⟩
    have ht : k = 2 := by
      obtain ⟨t,s,hne⟩ := hu
      have hts : t ≠ s := fun e => hne (congrArg a e)
      have hval := mt Fin.ext hts
      omega
    subst k
    exact pair_lower ha hn
  exact uniform_lower ha hu i hn

def active (b : Fin n → ℝ) := univ.filter fun j => 0 < b j
def unequal (b : Fin n → ℝ) := ∃ i ∈ active b, ∃ j ∈ active b, b i ≠ b j

theorem strip {b : Fin n → ℝ} (hb : ∀ j, 0 ≤ b j) :
    ∃ a : Fin (active b).card → ℝ, (∀ t, 0 < a t) ∧ Pad a b ∧ (varied a ↔ unequal b) := by
  let f := (active b).orderIsoOfFin rfl
  let g : Fin (active b).card ↪ Fin n := ⟨fun t => (f t).val,
    fun _ _ h => f.injective (Subtype.ext h)⟩
  have hi (t) : g t ∈ active b := (f t).property
  have hj (j) (h : j ∈ active b) : ∃ t, g t = j :=
    ⟨f.symm ⟨j,h⟩,congrArg Subtype.val (f.apply_symm_apply ⟨j,h⟩)⟩
  refine ⟨fun t => b (g t),fun t => (mem_filter.mp (hi t)).2,
    ⟨g,fun _ => rfl,fun j h => hj j (mem_filter.mpr
      ⟨mem_univ _,lt_of_le_of_ne (hb j) (Ne.symm h)⟩)⟩,?_,?_⟩
  · rintro ⟨t,u,h⟩; exact ⟨_,hi t,_,hi u,h⟩
  · rintro ⟨i,hi',j,hj',h⟩
    obtain ⟨t,rfl⟩ := hj i hi'
    obtain ⟨u,rfl⟩ := hj j hj'
    exact ⟨t,u,h⟩

theorem zero_row {b : Fin n → ℝ} (hb : ∀ j, 0 ≤ b j) (he : ¬(active b).Nonempty) :
    nguyen b = 0 := by
  have h (j : Fin n) : b j = 0 := le_antisymm
    (le_of_not_gt fun p => he ⟨j,mem_filter.mpr ⟨mem_univ _,p⟩⟩) (hb _)
  have hs : ∑ j, b j = 0 := sum_eq_zero fun j _ => h j
  simp [nguyen,hs]

theorem no_improvement {b : Fin n → ℝ} (hb : ∀ j, 0 ≤ b j)
    (h : ¬(3 ≤ (active b).card ∧ unequal b)) {N : Factor} (hn : Valid N) :
    nguyen b ≤ N n b := by
  by_cases he : (active b).Nonempty
  · obtain ⟨a,ha,hp,hv⟩ := strip hb
    have hne : Nonempty (Fin (active b).card) := ⟨⟨0,card_pos.mpr he⟩⟩
    rw [nguyen_pad ha hp,←hn.2.1 (fun j => (ha j).le) hp]
    exact sharp_cases ha (fun h' => h ⟨h'.1,hv.mp h'.2⟩) hn
  rw [zero_row hb he]
  exact hn.1 n b hb

theorem improve {b : Fin n → ℝ} (hb : ∀ j, 0 ≤ b j) (hk : 3 ≤ (active b).card)
    (hu : unequal b) :
    ∃ N : Factor, Valid N ∧ Homogeneous N ∧ N n b < nguyen b := by
  obtain ⟨a,ha,hp,hv⟩ := strip hb
  have hne : Nonempty (Fin (active b).card) := ⟨⟨0,by omega⟩⟩
  obtain ⟨N,hn,hl⟩ := strict_improvement ha hk (hv.mpr hu)
  obtain ⟨M,hm,hh,he⟩ := lift_home ha hn
  refine ⟨M,hm,hh,?_⟩
  rw [nguyen_pad ha hp,←hm.2.1 (fun j => (ha j).le) hp,he]
  exact hl

theorem question5 {b : Fin n → ℝ} (hb : ∀ j, 0 ≤ b j) :
    (∃ N : Factor, Valid N ∧ N n b < nguyen b) ↔
      3 ≤ (active b).card ∧ unequal b := by
  constructor
  · rintro ⟨N,hn,h⟩
    by_contra hh
    exact h.not_ge (no_improvement hb hh hn)
  · rintro ⟨hk,hu⟩
    obtain ⟨N,hn,_,h⟩ := improve hb hk hu
    exact ⟨N,hn,h⟩

theorem attainable {b : Fin n → ℝ} (hb : ∀ j, 0 ≤ b j) :
    ∃ N : Factor, Valid N ∧ Homogeneous N ∧ N n b = nguyen b := by
  by_cases he : (active b).Nonempty
  · obtain ⟨a,ha,hp,_⟩ := strip hb
    have hne : Nonempty (Fin (active b).card) := ⟨⟨0,card_pos.mpr he⟩⟩
    obtain ⟨N,hn,h⟩ := at_R ha
    obtain ⟨M,hm,hh,heq⟩ := lift_home ha hn
    refine ⟨M,hm,hh,?_⟩
    rw [←hm.2.1 (fun j => (ha j).le) hp,heq,h,nguyen_pad ha hp]
  obtain ⟨N,hn,_⟩ := at_R (a:=fun _ : Fin 1 => (1:ℝ)) (fun _ => one_pos)
  refine ⟨homog 1 N,homog_valid hn one_pos,homog_scale _ _,?_⟩
  have h0 : (fun i => (0:ℝ)*b i) = b := by
    funext i
    rw [zero_mul]
    exact le_antisymm (hb i) (le_of_not_gt fun p => he ⟨i,mem_filter.mpr ⟨mem_univ _,p⟩⟩)
  have hz := homog_scale 1 N n b 0 le_rfl
  rw [h0,zero_mul] at hz
  exact hz.trans (zero_row hb he).symm
end Best
