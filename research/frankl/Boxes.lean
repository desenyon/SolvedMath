import Blocks
/-! Products on five independent blocks. Cardinalities and signed
frequencies factor without reducing a large explicit family. -/
open Finset
namespace Frankl.Obstacle
abbrev Part := Finset (Finset (Fin 6))
abbrev U := Fin 5 × Fin 6
abbrev Family := Finset (Finset U)

def line (G : Part) (u : Fin 5 → ↥G) : Finset U := stack (fun a : ↥G => a.val) u
def box (G : Part) : Family := univ.image (line G)

theorem member {G : Part} {u : Fin 5 → ↥G} {i : Fin 5} {y : Fin 6} :
    (i,y) ∈ line G u ↔ y ∈ (u i).val := mem_stack

theorem line_inj (G : Part) : Function.Injective (line G) := by
  intro u v h
  funext i
  apply Subtype.ext
  ext y
  rw [← member,← member,h]

theorem box_card (G : Part) : (box G).card = G.card ^ 5 := by
  rw [box,card_image_of_injective _ (line_inj G)]
  simp

theorem box_sum (G : Part) (i : Fin 5) (y : Fin 6) :
    ∑ S ∈ box G, sign (i,y) S = (∑ a ∈ G, sign y a) * (G.card:ℤ)^4 := by
  let c (a : ↥G) := sign y a.val
  have eq (u : Fin 5 → ↥G) : sign (i,y) (line G u) = c (u i) := by
    simp only [sign,c,member]
  have d := Fintype.prod_sum (κ := fun _ : Fin 5 => ↥G) (spike i c)
  simp only [spike_prod] at d
  rw [box,sum_image (line_inj G).injOn]
  simp only [eq]
  rw [← d,← mul_prod_erase _ _ (mem_univ i)]
  have f : (∑ j : ↥G, spike i c i j) = ∑ a ∈ G, sign y a := by
    simp only [spike,ite_true,c]
    exact sum_coe_sort G (sign y)
  rw [f]
  have g : (∏ k ∈ univ.erase i, ∑ j : ↥G, spike i c k j) =
      ∏ _k ∈ univ.erase i, (G.card:ℤ) := by
    refine prod_congr rfl (fun k hk => ?_)
    simp [spike,(mem_erase.mp hk).1]
  rw [g]
  simp [prod_const,card_erase_of_mem]

theorem box_union {G H J : Part}
    (h : ∀ A ∈ G, ∀ B ∈ H, A ∪ B ∈ J) {S T} (a : S ∈ box G) (b : T ∈ box H) :
    S ∪ T ∈ box J := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp a
  obtain ⟨v,_,rfl⟩ := mem_image.mp b
  let r (i) : ↥J := ⟨_,h _ (u i).property _ (v i).property⟩
  refine mem_image.mpr ⟨r,mem_univ _,?_⟩
  ext ⟨i,y⟩
  simp only [member,mem_union,r]

theorem red_empty : ∅ ∈ box red := by
  refine mem_image.mpr ⟨fun _ => ⟨∅,base.2.2.1⟩,mem_univ _,?_⟩
  ext ⟨i,y⟩
  simp [member]

theorem blue_top : univ ∈ box blue := by
  refine mem_image.mpr ⟨fun _ => ⟨univ,base.2.2.2.1⟩,mem_univ _,?_⟩
  ext ⟨i,y⟩
  simp [member]

theorem apart : Disjoint (box red) (box blue) := by
  apply disjoint_left.mpr
  intro S l h
  obtain ⟨u,_,rfl⟩ := mem_image.mp l
  obtain ⟨v,_,e⟩ := mem_image.mp h
  have g : (v 0).val = (u 0).val := by
    ext y
    rw [← member,← member,e]
  exact base.2.2.2.2.1 _ (v 0).property (by rw [g];exact (u 0).property)
end Frankl.Obstacle
