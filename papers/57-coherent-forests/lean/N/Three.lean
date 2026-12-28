module
public import N.Lift

@[expose] public section
noncomputable section
namespace Coherent
open Set
open scoped Classical
variable {E V : Type} {X Y D : Set E} {G : Ends E V} {a b c : E} {v : V}

def recolor (G : Ends E V) (v : V) (a b : E) (f : E → Bool) (e : E) :=
  if hit G v e then (if e = a ∨ e = b then f a else !f a) else f e

variable [Finite E] [Finite V]

theorem restore (p : Sparse G 2 D) (pa : hit G v a)
    (sub : star G v D ⊆ {a,b,c}) {f : E → Bool}
    (h : Colors (link G v a b) (cut G v a b D) f) :
    Colors G D (recolor G v a b f) := by
  apply lift (v := v) p h
  · intro e he ne
    have l : e ≠ a := by grind
    exact ⟨⟨he,Or.inl ne⟩,by simp [link,l],by simp [recolor,ne]⟩
  intro u w du dw pu pw ne eq W x y
  have r := sub (show u ∈ star G v D from ⟨du,pu⟩)
  have s := sub (show w ∈ star G v D from ⟨dw,pw⟩)
  simp only [mem_insert_iff,mem_singleton_iff] at r s
  simp only [recolor,pu,pw,↓reduceIte] at eq
  have k : (u = a ∧ w = b) ∨ (u = b ∧ w = a) := by
    cases e : f a <;> rw [e] at eq <;> split_ifs at eq <;> grind
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨⟨⟨du,Or.inr ⟨rfl,dw⟩⟩,by simp [recolor,pu]⟩,by simpa [In,link] using And.intro x y⟩
  exact Or.inr ⟨⟨⟨dw,Or.inr ⟨rfl,du⟩⟩,by simp [recolor,pw]⟩,by simpa [In,link] using And.intro y x⟩

def Solved (G : Ends E V) (X Y : Set E) :=
  ∃ f : E → Bool, Colors G X f ∧ Colors G Y f

def Below (E V : Type) (n : ℕ) :=
  ∀ (G : Ends E V) (X Y : Set E), (X ∪ Y).ncard < n → Near X Y →
    Sparse G 2 X → Sparse G 2 Y → Solved G X Y

theorem three (h : Near X Y) (l : Sparse G 2 X) (r : Sparse G 2 Y)
    (ih : Below E V (X ∪ Y).ncard)
    (st : star G v (X ∪ Y) = {a,b,c}) (ab : a ≠ b)
    (p : ¬Danger G v X a b ∧ ¬Danger G v Y a b) : Solved G X Y := by
  have i : a ∈ star G v (X ∪ Y) := by rw [st]; simp
  have j : b ∈ star G v (X ∪ Y) := by rw [st]; simp
  have z : cut G v a b X ∪ cut G v a b Y ⊂ X ∪ Y := by
    refine ⟨fun _ t => t.elim (fun e => Or.inl e.1) (fun e => Or.inr e.1),fun k => ?_⟩
    have w := k j.1
    have f := j.2
    simp only [cut,mem_union,mem_ofPred_eq] at w
    tauto
  obtain ⟨f,fx,fy⟩ := ih (link G v a b) _ _ (ncard_lt_ncard z)
    ⟨cutDiff h.1 j.2,cutDiff h.2 j.2⟩ (safe l i.2 p.1) (safe r i.2 p.2)
  have u (D) (g : D ⊆ X ∪ Y) : star G v D ⊆ {a,b,c} := by
    rw [←st]
    exact fun _ t => ⟨g t.1,t.2⟩
  exact ⟨_,restore l i.2 (u _ subset_union_left) fx,restore r i.2 (u _ subset_union_right) fy⟩
