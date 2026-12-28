module
public import N.Base

@[expose] public section
noncomputable section
namespace Lift

abbrev Row := P → F
def pair (g : Row) (i : Fin 3) : F := g (i,true) + g (i,false)
def ones (g : Row) : F := ∑ i : Fin 3, g (i,true)
def cost (m : Bool) (g : Row) : F := if m then ones g else ∑ i, pair g i
def proj (m : Bool) (g : Row) : Prop :=
  ∀ i, pair g i + (if m then 0 else ones g) = 0

def row (f : E → F) (b : Bool) : Row := fun p => f (some (b,p))

theorem upper (m : Bool) (f : E → F) (b : Bool) (i : Fin 3) :
    (∑ x, f x • col m x) (some (b,i)) =
    pair (row f b) i + (if m then 0 else ones (row f b)) := by
  cases m <;> cases b <;>
    simp [Finset.sum_apply,Fintype.sum_option,Fintype.sum_prod_type,
      col,bit,pair,row,ones,mul_add,Finset.sum_add_distrib,mul_ite,add_assoc,
      add_comm]

theorem lower (m : Bool) (f : E → F) :
    (∑ x, f x • col m x) none =
    f none + (cost m (row f true) + cost m (row f false)) := by
  cases m <;> simp [Finset.sum_apply,Fintype.sum_option,Fintype.sum_prod_type,
    col,bit,cost,row,ones,pair]

theorem relation (m : Bool) (f : E → F) :
    (∑ x, f x • col m x) = 0 ↔ (∀ b, proj m (row f b)) ∧
      f none + (cost m (row f true) + cost m (row f false)) = 0 := by
  constructor
  · intro h
    exact ⟨fun b i => by rw [← upper,h]; rfl, by rw [← lower,h]; rfl⟩
  rintro ⟨p,c⟩
  funext x
  rcases x with _ | ⟨b,i⟩
  · exact (lower m f).trans c
  exact (upper m f b i).trans (p b i)
