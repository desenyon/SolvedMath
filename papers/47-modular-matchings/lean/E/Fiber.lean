module
public import E.Expose

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical

variable {R I : Type} [CommRing R] [Fintype R] [Fintype I] [DecidableEq I]
    (M : Mix) (p : I → Dist R)

theorem event_atom {q : Dist R} (hq : Allowed M q) (P : R → Prop)
    (h : ∀ a, P a → ¬P (a+1)) : pr q P ≤ M.rho := by
  obtain ⟨u,w,t⟩ := pair_mass M hq
  have g : ∃ a, M.t ≤ q.wt a ∧ ¬P a := by
    by_cases v : P u
    · exact ⟨u+1,t,h u v⟩
    exact ⟨u,w,v⟩
  obtain ⟨a,ha,b⟩ := g
  have c : pr q P + pr q (fun y => y=a) ≤ 1 := by
    unfold pr
    rw [← avg_add]
    apply avg_bound
    intro y
    by_cases e : y=a
    · simp [e,b]
    simpa [e] using ind_le_one (P y)
  rw [show pr q (fun y => y=a) = q.wt a from mass_id _ _] at c
  unfold Mix.rho
  linarith

theorem event_coord (hp : ∀ i, Allowed M (p i)) (i : I) (P : (I → R) → Prop)
    (h : ∀ x a, P (update x i a) → ¬P (update x i (a+1))) :
    pr (joint p) P ≤ M.rho := by
  rw [pr,resample_one p i]
  exact avg_bound _ (fun x => event_atom M (hp i) _ (h x))

theorem event_many (hp : ∀ i, Allowed M (p i)) {J : Type} (s : Finset J) (f : J → I)
    (P : J → (I → R) → Prop)
    (diag : ∀ i ∈ s, ∀ x a, P i (update x (f i) a) → ¬P i (update x (f i) (a+1)))
    (other : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x a, P j (update x (f i) a) → P j x) :
    pr (joint p) (fun x => ∀ j ∈ s, P j x) ≤ M.rho ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simpa using pr_le (joint p) (fun x => ∀ j ∈ (∅ : Finset J), P j x)
  | @insert i s hi ih =>
    have g := ih (fun j hj => diag j (mem_insert_of_mem hj))
      (fun j hj k hk => other j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    rw [card_insert_of_notMem hi,pow_succ',pr,resample_one p (f i)]
    apply le_trans _ (mul_le_mul_of_nonneg_left g M.rho_nn)
    rw [pr,← avg_mul]
    apply avg_le
    intro x
    by_cases h : ∀ j ∈ s, P j x
    · rw [yes h,mul_one]
      apply le_trans _ (event_atom M (hp (f i)) (fun a => P i (update x (f i) a))
        (diag i (mem_insert_self _ _) x))
      exact pr_mono _ fun _ v => v i (mem_insert_self _ _)
    have t (a : R) : ¬∀ j ∈ insert i s, P j (update x (f i) a) := by
      intro e
      exact h (fun j hj => other i (mem_insert_self _ _) j (mem_insert_of_mem hj)
        (fun z => hi (z.symm ▸ hj)) x a (e j (mem_insert_of_mem hj)))
    simp only [no h,no (t _),avg_const,mul_zero]
    exact le_rfl

variable {V : Type} [Fintype V] [DecidableEq V] {r s k : ℕ}
    {x : V} {U : Finset V} {W : AddSubgroup R}

theorem tail_step (q : Weights V (Dist R)) (hq : ∀ E, Allowed M (q E))
    (A : Weights V R) (hx : x ∉ U) (hu : U.card = s+(r+1)+k)
    (h : ¬ Bad r s W U A) :
    pr (joint q) (fun X => Bad r (s+(r+2)) W (insert x U) (expose x A X)) ≤ M.rho^(k+1) := by
  unfold Bad at h
  push Not at h
  obtain ⟨T,ht,ct,nz⟩ := h
  have t : (U \ T).card = r+1+k := by rw [card_sdiff_of_subset ht,hu,ct];omega
  obtain ⟨C,hc,cc⟩ := exists_subset_card_eq (show r ≤ (U \ T).card by omega)
  let J := (U \ T) \ C
  have cj : J.card = k+1 := by
    unfold J
    rw [card_sdiff_of_subset hc,cc,t]
    omega
  let f (i : V) := insert i C
  let S (i : V) := f i ∪ T
  have u (i) (hi : i ∈ J) : f i ⊆ U \ T :=
    insert_subset_iff.mpr ⟨(mem_sdiff.mp hi).1,hc⟩
  have c (i) (hi : i ∈ J) : (f i).card = r+1 := by
    rw [show f i = insert i C from rfl,card_insert_of_notMem (mem_sdiff.mp hi).2,cc]
  have hs (i) (hi : i ∈ J) : S i ⊆ U := union_subset ((u i hi).trans sdiff_subset) ht
  have dis (i) (hi : i ∈ J) : Disjoint (f i) T :=
    disjoint_left.mpr fun _ a => (mem_sdiff.mp (u i hi a)).2
  let P (i) (X : Weights V R) := tag W (pm (r+2) (expose x A X) (insert x (S i))) = 0
  rw [← cj]
  refine le_trans ?_ (event_many M q hq J (fun i => insert x (f i)) P ?_ ?_)
  · apply pr_mono
    intro X H i hi
    apply (tag_zero _ _).mpr
    apply H _ (insert_subset_insert x (hs _ hi))
    rw [card_insert_of_notMem (show x ∉ S i from fun b => hx (hs i hi b))]
    unfold S
    rw [card_union_of_disjoint (dis i hi),c i hi,ct]
    omega
  · intro i hi X a h₁ h₂
    unfold P at h₁ h₂
    rw [expose_step W A X (show x ∉ S i from fun b => hx (hs i hi b)) (show x ∉ f i from fun b => hx (mem_sdiff.mp (u i hi b)).1)
      (c i hi),h₁,zero_add] at h₂
    unfold S coef at h₂
    rw [ite_eq_left subset_union_left,union_sdiff_cancel_left (dis i hi)] at h₂
    exact nz ((tag_zero _ _).mp h₂)
  intro i hi j hj ne X a H
  have out : i ∉ insert x (S j) := by
    have v := mem_sdiff.mp hi
    have w := mem_sdiff.mp v.1
    simp [S,f,ne,v.2,w.2,show i ≠ x from fun z => hx (z ▸ w.1)]
  have eq : pm (r+2) (expose x A (update X (insert x (f i)) a)) (insert x (S j)) =
      pm (r+2) (expose x A X) (insert x (S j)) := by
    apply pm_congr
    intro E he
    have w : E ≠ insert x (f i) := fun e => out (he (e.symm ▸ mem_insert_of_mem
      (mem_insert_self i C)))
    simp [expose,update_of_ne w]
  unfold P at *
  rwa [eq] at H
