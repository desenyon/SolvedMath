module
public import N.Bits
public import N.Simple

@[expose] public section
namespace Stars

theorem impossible (f : E → Bool) (l : Valid G s f) (k : Valid G t f) : False := by
  let a := fun i => f (rim i)
  let p := fun i => f (left i)
  have r : Legal a p := wheels l k false
  have q : Legal a (fun i => p (i+3)) := by
    have u : (fun i : I => f (fan true i)) = fun i => p (i+3) :=
      funext fun i => (outside l k (i+3)).symm
    have g := wheels l k true
    rw [u] at g
    exact g
  exact notOne l (a 0) (mono a p r q)
