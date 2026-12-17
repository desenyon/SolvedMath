import Palette

/-! Products of any number of independent blocks, at least two. -/
open Finset
namespace Frankl.Palette
abbrev Index (n : ℕ) := Fin (n+2)
abbrev U (d n : ℕ) := Index n × Slot d
abbrev Family (d n : ℕ) := Finset (Finset (U d n))
variable {d n : ℕ}

def line (G : Parts d) (u : Index n → ↥G) : Finset (U d n) :=
  stack (fun a : ↥G => a.val) u

def box (n : ℕ) (G : Parts d) : Family d n := univ.image (line (n := n) G)

theorem member {G : Parts d} {u : Index n → ↥G} {i : Index n} {y : Slot d} :
    (i,y) ∈ line G u ↔ y ∈ (u i).val := mem_stack

def atBlock (S : Finset (U d n)) (i : Index n) := univ.filter fun y => (i,y) ∈ S

@[simp] theorem in_block {S : Finset (U d n)} {i : Index n} {y : Slot d} :
    y ∈ atBlock S i ↔ (i,y) ∈ S := by simp [atBlock]

theorem box_iff {G : Parts d} {S : Finset (U d n)} :
    S ∈ box n G ↔ ∀ i, atBlock S i ∈ G := by
  constructor
  · intro h
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    intro i
    have e : atBlock (line G u) i = (u i).val := by ext; simp [member]
    rw [e]
    exact (u i).property
  intro h
  refine mem_image.mpr ⟨fun i => ⟨atBlock S i,h i⟩,mem_univ _,?_⟩
  ext ⟨i,y⟩
  exact member.trans in_block

theorem line_inj (G : Parts d) : Function.Injective (line (n := n) G) := by
  intro u v h
  funext i
  apply Subtype.ext
  ext y
  rw [← member,← member,h]

theorem box_card (n : ℕ) (G : Parts d) : (box n G).card = G.card ^ (n+2) := by
  rw [box,card_image_of_injective _ (line_inj G)]
  simp [Index]

theorem box_sum (G : Parts d) (i : Index n) (y : Slot d) :
    ∑ S ∈ box n G, sign (i,y) S = (∑ a ∈ G, sign y a) * (G.card:ℤ)^(n+1) := by
  let c (a : ↥G) := sign y a.val
  have eq (u : Index n → ↥G) : sign (i,y) (line G u) = c (u i) := by
    simp only [sign,c,member]
  have v := Fintype.prod_sum (κ := fun _ : Index n => ↥G) (spike i c)
  simp only [spike_prod] at v
  rw [box,sum_image (line_inj G).injOn]
  simp only [eq]
  rw [← v,← mul_prod_erase _ _ (mem_univ i)]
  have f : (∑ j : ↥G, spike i c i j) = ∑ a ∈ G, sign y a := by
    simp only [spike,ite_true,c]
    exact sum_coe_sort G (sign y)
  rw [f]
  have g : (∏ k ∈ univ.erase i, ∑ j : ↥G, spike i c k j) =
      ∏ _k ∈ univ.erase i, (G.card:ℤ) := by
    refine prod_congr rfl (fun k hk => ?_)
    simp [spike,(mem_erase.mp hk).1]
  rw [g]
  simp [prod_const,card_erase_of_mem,Index]
end Frankl.Palette
