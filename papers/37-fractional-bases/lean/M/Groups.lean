module
public import M.Pack
public import Mathlib.GroupTheory.GroupAction.Basic

@[expose] public section
noncomputable section
namespace Bases
open Finset Equiv
variable {G K T : Type} [Group G] [Fintype G] [Fintype K] [DecidableEq K] [Fintype T]

def uniform (G : Type) [Fintype G] (_ : G) := (Fintype.card G : ℝ)⁻¹
def translates (c : G →* Perm K) (s : Finset K) (g : G) := s.map (c g).toEmbedding
def Transitive (c : G →* Perm K) := ∀ i j, ∃ g, c g i = j

theorem uniform_sum (T : Type) [Fintype T] [Nonempty T] : ∑ t, uniform T t = 1 := by
  have hp : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [uniform,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hp]

variable {c : G →* Perm K} {s : Finset K}
omit [Fintype K] [Fintype G] [DecidableEq K] in
theorem translate_base (hd : Determines (fun g i => c g i) s) (t : G) :
    Determines (fun g i => c g i) (translates c s t) := by
  intro g h he
  apply mul_right_cancel (b:=t)
  apply hd
  intro i hi
  change c (g*t) i = c (h*t) i
  rw [map_mul,map_mul,Perm.mul_apply,Perm.mul_apply]
  exact he _ (mem_map.mpr ⟨i,hi,rfl⟩)

omit [Fintype K] in
theorem equal_frequency (ht : Transitive c) (s : Finset K) (i j : K) :
    frequency (uniform G) (translates c s) i = frequency (uniform G) (translates c s) j := by
  obtain ⟨g,rfl⟩ := ht i j
  unfold frequency
  rw [←Equiv.sum_comp (Equiv.mulLeft g) (fun t =>
    if c g i ∈ translates c s t then uniform G t else 0)]
  apply sum_congr rfl
  intro t _
  have he : c g i ∈ translates c s (g*t) ↔ i ∈ translates c s t := by
    simp only [translates,mem_map,map_mul,Equiv.coe_toEmbedding,Perm.mul_apply,
      Equiv.apply_eq_iff_eq]
  change _ = if c g i ∈ translates c s (g*t) then uniform G (g*t) else 0
  simp only [he,uniform]

theorem group_packing (ht : Transitive c) (hd : Determines (fun g i => c g i) s) :
    Packing (fun g i => c g i) (translates c s) (uniform G) (s.card / (Fintype.card K:ℝ)) := by
  refine ⟨translate_base hd,fun _ => by unfold uniform; positivity,uniform_sum G,?_⟩
  intro i
  have : Nonempty K := ⟨i⟩
  apply le_of_eq
  rw [eq_div_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card K:ℝ) ≠ 0),mul_comm,←nsmul_eq_mul,
    ←card_univ,←sum_const]
  calc
    _ = ∑ j, frequency (uniform G) (translates c s) j :=
      sum_congr rfl fun j _ => equal_frequency ht s i j
    _ = _ := by
      unfold frequency
      rw [sum_comm]
      have hh (t : G) : (∑ x, if x ∈ translates c s t then uniform G t else 0) =
          s.card * uniform G t := by
        rw [sum_ite_mem univ (translates c s t) (fun _ => uniform G t),univ_inter,sum_const,
          translates,card_map,nsmul_eq_mul]
      simp only [hh,←Finset.mul_sum,uniform_sum,mul_one]

omit [Fintype K] in
theorem disjoint_packing [Nonempty T] {H : Type} {d : H → K → K} {B : T → Finset K}
    (hd : ∀ t, Determines d (B t)) (hj : ∀ i t u, i ∈ B t → i ∈ B u → t = u) :
    Packing d B (uniform T) (Fintype.card T:ℝ)⁻¹ := by
  refine ⟨hd,fun _ => by unfold uniform; positivity,uniform_sum T,?_⟩
  intro i
  unfold frequency
  by_cases h : ∃ t, i ∈ B t
  · obtain ⟨t,ht⟩ := h
    rw [sum_eq_single t,ite_eq_left ht]
    · exact le_rfl
    · exact fun u _ hne => ite_eq_right fun hu => hne (hj i u t hu ht)
    · simp
  push Not at h
  simp only [ite_eq_right (h _),sum_const_zero]
  positivity

end Bases
