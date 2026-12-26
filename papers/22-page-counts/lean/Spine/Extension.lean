module
public import Spine.Obstructions
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace Spine
open Finset Fintype
variable {C : Type} [DecidableEq C] [Inhabited C] {d : ℕ}

abbrev Family (C : Type) (d : ℕ) := Finset (Fin d → C)
def front (a : C) (x : Fin d → C) : Fin (d+1) → C := Fin.cons a x

omit [DecidableEq C] [Inhabited C] in
@[simp] theorem front_zero (a : C) (x : Fin d → C) : front a x 0 = a := by simp [front]
omit [DecidableEq C] [Inhabited C] in
@[simp] theorem front_succ (a : C) (x : Fin d → C) (i : Fin d) :
    front a x i.succ = x i := by simp [front]

omit [DecidableEq C] [Inhabited C] in
theorem front_inj (a : C) : Function.Injective (front (d:=d) a) := by
  intro x y h
  funext j
  simpa using congrFun h j.succ

theorem front_proj (S : Family C d) (a : C) (i : Fin d) :
    #(proj (S.image (front a)) i.succ) ≤ #(proj S i) := by
  apply le_trans _ (card_image_le (f:=front a) (s:=proj S i))
  apply card_le_card
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨hide i x,mem_image_of_mem _ hx,?_⟩
  funext j
  cases j using Fin.cases with
  | zero => simp [hide,Ne.symm (Fin.succ_ne_zero i)]
  | succ j =>
    by_cases h : j=i
    · subst j; simp [hide]
    · simp [hide,h]

theorem cube_mass (L : Fin (d+1) → Finset C) (hl : ∀ i, #(L i)=d+1) :
    mass univ (piFinset L) ≤ (d+1)^(d+1) := by
  have hc : ∀ i, #(proj (piFinset L) i) ≤ (d+1)^d := by
    intro i
    have hf : fixedOff (univ.erase i) (proj (piFinset L) i) := by
      intro x hx y hy j hj
      have h : j=i := by simpa using hj
      subst j
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hy
      simp [hide]
    have h : ∀ j ∈ univ.erase i, #(colors (proj (piFinset L) i) j) ≤ d+1 := by
      intro j hj
      apply le_trans _ (hl j).le
      apply card_le_card
      intro c h
      obtain ⟨x,hx,rfl⟩ := color_iff.mp h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
      simpa [hide,(mem_erase.mp hj).1] using mem_piFinset.mp hw j
    have g := product_le hf h
    rwa [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,Nat.add_sub_cancel] at g
  have g := sum_le_card_nsmul univ _ _ (fun i _ => hc i)
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,← pow_succ'] at g
  exact g

theorem grow (L : Fin (d+1) → Finset C) (hl : ∀ i, #(L i)=d+1) (a : C) (ha : a ∉ L 0)
    {S : Family C d} (hs : deficient S) (hn : #S = threshold d)
    (ht : ∀ x ∈ S, ∀ i, x i ∈ L i.succ) :
    deficient (piFinset L ∪ S.image (front a)) ∧
    #(piFinset L ∪ S.image (front a)) = threshold (d+1) := by
  let B := piFinset L
  let V := S.image (front a)
  have hdis : Disjoint B V := by
    apply disjoint_left.mpr
    intro y hy h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ha (by simpa using mem_piFinset.mp hy 0)
  have he : #B=(d+1)^(d+1) := by
    rw [show B=piFinset L from rfl,card_piFinset]
    simp_rw [hl]
    simp
  have hv : #V=#S := card_image_of_injective _ (front_inj a)
  have hzero : #(proj (B ∪ V) 0) ≤ #(proj B 0) := by
    apply card_le_card
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rcases mem_union.mp hx with h|h
    · exact mem_image_of_mem _ h
    obtain ⟨x,hw,rfl⟩ := mem_image.mp h
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #(L 0) by rw [hl]; omega)
    refine mem_image.mpr ⟨front b x,mem_piFinset.mpr ?_,hide_iff.mpr ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hb
      | succ i => simpa using ht _ hw i
    · intro j hj
      cases j using Fin.cases <;> simp_all only [ne_eq,not_true_eq_false,front_succ]
  have hj : ∀ j : Fin d, #(proj (B ∪ V) j.succ) ≤ #(proj B j.succ) + #(proj S j) := by
    intro j
    unfold proj
    rw [image_union]
    exact (card_union_le ..).trans (Nat.add_le_add_left (front_proj S a j) _)
  have hg : mass univ (B ∪ V) ≤ mass univ B + mass univ S := by
    unfold mass
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ (fun i => #(proj B i)),add_assoc,← sum_add_distrib]
    exact Nat.add_le_add hzero (sum_le_sum (fun j _ => hj j))
  have hb : mass univ B ≤ (d+1)^(d+1) := cube_mass L hl
  have hh := hg.trans_lt (Nat.add_lt_add_of_le_of_lt hb hs)
  change deficient (B ∪ V) ∧ #(B ∪ V) = _
  unfold deficient
  rw [card_union_of_disjoint hdis,he,hv]
  exact ⟨hh,by rw [hn,threshold]⟩
