module
public import N.Wheels

@[expose] public section
namespace Stars

def word (a b c d e : Bool) (i : I) : Bool :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

theorem collect (p : I → Bool) :
    ∃ a b c d e, p = word a b c d e := by
  refine ⟨p 0,p 1,p 2,p 3,p 4,?_⟩
  funext i
  have h : ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  rcases h i with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem check :
    ∀ a b c d e g h j k l : Bool,
      let r := word a b c d e
      let p := word g h j k l
      Legal r p → Legal r (fun i => p (i+3)) → ∀ i, r i = r 0 := by
  unfold Legal
  decide +kernel

theorem mono (r p : I → Bool) (x : Legal r p) (y : Legal r (fun i => p (i+3))) :
    ∀ i, r i = r 0 := by
  obtain ⟨a,b,c,d,e,rfl⟩ := collect r
  obtain ⟨g,h,j,k,l,rfl⟩ := collect p
  exact check a b c d e g h j k l x y
