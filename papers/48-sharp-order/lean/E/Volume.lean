module
public import E.Mean

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {n d : ℕ}

def Separate (s : Finset (V F n)) (I : Finset (Fin n)) :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ c : F,
    ∀ x ∈ s, ∀ y ∈ s, x i = y i → x i ≠ c → x j = y j

def Fixed (s : Finset (V F n)) (I : Finset (Fin n)) :=
  ∀ i ∉ I, ∀ x ∈ s, ∀ y ∈ s, x i = y i

theorem volume (I : Finset (Fin n)) (s : Finset (V F n)) (u : Separate s I) (v : Fixed s I) :
    #s ≤ 1 + #I * (Fintype.card F - 1) := by
  induction I using Finset.strongInductionOn generalizing s with
  | _ I ih =>
  rcases I.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp only [card_empty,zero_mul]
    exact card_le_one.mpr fun x hx y hy => funext fun i => v i (notMem_empty _) x hx y hy
  have ex (j : Fin n) : ∃ c : F, j ∈ I.erase i →
      ∀ x ∈ s, ∀ y ∈ s, x i = y i → x i ≠ c → x j = y j := by
    by_cases g : j ∈ I.erase i
    · obtain ⟨c,h⟩ := u i hi j (mem_erase.mp g).2 (mem_erase.mp g).1.symm
      exact ⟨c,fun _ => h⟩
    exact ⟨0,fun h => (g h).elim⟩
  choose c hc using ex
  let J (a : F) := (I.erase i).filter (fun j => c j = a)
  let S (a : F) := s.filter fun x => x i = a
  have ht (a : F) : #(S a) ≤ 1 + #(J a) * (Fintype.card F - 1) := by
    have jsub : J a ⊆ I.erase i := filter_subset _ _
    have sub : S a ⊆ s := filter_subset _ _
    apply ih (J a) (Finset.ssubset_of_subset_of_ssubset jsub (erase_ssubset hi))
    · intro k hk l hl h
      obtain ⟨b,hb⟩ := u k (mem_of_mem_erase (jsub hk)) l (mem_of_mem_erase (jsub hl)) h
      exact ⟨b,fun x hx y hy => hb x (sub hx) y (sub hy)⟩
    intro j hj x hx y hy
    by_cases h : j ∈ I
    · have e : x i = a := (mem_filter.mp hx).2
      have g : x i = y i := e.trans (mem_filter.mp hy).2.symm
      by_cases r : j = i
      · exact r.symm ▸ g
      have he := mem_erase.mpr ⟨r,h⟩
      exact hc j he x (sub hx) y (sub hy) g fun z => hj (mem_filter.mpr ⟨he,z.symm.trans e⟩)
    exact v j h x (sub hx) y (sub hy)
  have hs : #s = ∑ a, #(S a) := card_eq_sum_card_fiberwise (s:=s) (f:=fun x : V F n => x i) (fun _ _ => mem_univ _)
  have hj : #(I.erase i) = ∑ a, #(J a) := card_eq_sum_card_fiberwise (f:=c) (fun _ _ => mem_univ _)
  rw [hs]
  apply le_trans (sum_le_sum fun a _ => ht a)
  rw [sum_add_distrib,← sum_mul,← hj,sum_const,card_univ,smul_eq_mul,mul_one]
  have e : #I = #(I.erase i) + 1 := (card_erase_add_one hi).symm
  conv => rhs; rw [e,add_mul,one_mul]
  have := Fintype.card_pos (α:=F)
  omega

def cap (q : ℝ) (d : ℕ) := (1 + d * (q-1)) / q^d

theorem cap_nonneg {q : ℝ} (hq : 1 ≤ q) (d : ℕ) : 0 ≤ cap q d := by
  unfold cap
  have : 0 < q := by linarith
  have : 0 ≤ q-1 := by linarith
  positivity
