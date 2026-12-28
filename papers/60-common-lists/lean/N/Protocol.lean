module
public import N.Gain

@[expose] public section
namespace Paint
variable {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι]

abbrev Table (ι α : Type) := ι → α → α → Prop
abbrev Policy (ι α : Type) := State ι α → Table ι α → State ι α

def Answers (M : ι → Matroid α) (p : State ι α) : Table ι α :=
  fun i => replies (M i) (p i)

def Can (c : α → ℕ) (p : State ι α) (a : Table ι α) (q : State ι α) : Prop :=
  ∃ i k s f, Move (arc (p i) c k (a i)) s f ∧ q = rotate p i f

def Legal (l : α → ℕ → ℕ) (r : Policy ι α) : Prop :=
  ∀ p a, Can (color l p) p a (r p a) ∨
    ((¬ ∃ q, Can (color l p) p a q) ∧ r p a = p)

omit [Fintype α] in
theorem policy (l : α → ℕ → ℕ) : ∃ r : Policy ι α, Legal l r := by
  classical
  have h (p : State ι α) (a : Table ι α) :
      ∃ z, Can (color l p) p a z ∨ ((¬ ∃ q, Can (color l p) p a q) ∧ z = p) := by
    by_cases b : ∃ q, Can (color l p) p a q
    · obtain ⟨q,t⟩ := b
      exact ⟨q,.inl t⟩
    exact ⟨p,.inr ⟨b,rfl⟩⟩
  choose r hr using h
  exact ⟨r,hr⟩

def Valid (M : ι → Matroid α) (d : ι → ℕ) (p : State ι α) :=
  Fits d p ∧ ∀ i, Good (M i) (p i)

def nextState (r : Policy ι α) (M : ι → Matroid α) (p : State ι α) :=
  r p (Answers M p)

variable {l : α → ℕ → ℕ} {M : ι → Matroid α} {d : ι → ℕ}
    {p : State ι α} {r : Policy ι α}

theorem progress (hr : Legal l r)
    (inc : ∀ x u v, u < v → v ≤ ∑ j, d j → l x u < l x v)
    (hp : Valid M d p) :
    (Valid M d (nextState r M p) ∧ energy l p < energy l (nextState r M p)) ∨
    (nextState r M p = p ∧ ∀ i, Good (M i) (color l p)) := by
  unfold nextState
  rcases hr p (Answers M p) with ⟨i,k,s,f,m,eq⟩|⟨none,fix⟩
  · left
    rw [eq]
    have hq : Fits d (rotate p i f) := by
      intro j x
      by_cases e : j = i
      · subst j
        simpa [rotate] using hp.1 i (f x)
      simpa [rotate,e] using hp.1 j x
    refine ⟨⟨hq,?_⟩,gain inc hp.1 hq m⟩
    intro j
    by_cases e : j = i
    · subst j
      simpa [rotate] using transfer (hp.2 i) m
    simpa [rotate,e] using hp.2 j
  right
  refine ⟨fix,fun i => no_move (hp.2 i) ?_⟩
  rintro ⟨k,s,f,m⟩
  exact none ⟨_,i,k,s,f,m,rfl⟩

theorem finish {B : ℕ} (hr : Legal l r)
    (inc : ∀ x u v, u < v → v ≤ ∑ j, d j → l x u < l x v)
    (bound : ∀ x j, j ≤ ∑ i, d i → l x j ≤ B)
    (t : ℕ) (hp : Valid M d p)
    (budget : cap (Fintype.card α) (∑ i, d i) B ≤ energy l p + t) :
    Valid M d ((nextState r M)^[t] p) ∧
    ∀ i, Good (M i) (color l ((nextState r M)^[t] p)) := by
  induction t generalizing p with
  | zero =>
    rcases progress hr inc hp with ⟨hq,hi⟩|⟨_,done⟩
    · have := upper bound hq.1
      omega
    exact ⟨hp,done⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    rcases progress hr inc hp with ⟨hq,hi⟩|⟨fix,done⟩
    · exact ih hq (by omega)
    rw [fix, Function.iterate_fixed fix]
    exact ⟨hp,done⟩

end Paint
