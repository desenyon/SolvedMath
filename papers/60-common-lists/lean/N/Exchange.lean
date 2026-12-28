module
public import N.Graph

@[expose] public section
namespace Paint
open Set Matroid
variable {α : Type}

def Good (M : Matroid α) (p : α → ℕ) : Prop :=
  ∀ j, M.Indep {x | p x = j}

def rem (p : α → ℕ) (x : α) := {z | p z = p x} \ {x}

def test (p : α → ℕ) (x y : α) : Set α := insert y (rem p x)

def arc (p c : α → ℕ) (k : ℕ) (a : α → α → Prop) (x y : α) : Prop :=
  p x ≠ p y ∧ (c x = k ∧ c y = k) ∧ a x y

def replies (M : Matroid α) (p : α → ℕ) (x y : α) : Prop :=
  M.Indep (test p x y)

variable {k : ℕ} {M : Matroid α} {p c : α → ℕ}

theorem ground (h : Good M p) (x : α) : x ∈ M.E :=
  (h (p x)).subset_ground (show x ∈ {z | p z = p x} from rfl)

theorem blocked (h : Good M p) {x y : α} (ne : y ≠ x) (eq : c x = k ∧ c y = k)
    (b : ¬ arc p c k (replies M p) x y) : y ∈ M.closure (rem p x) := by
  by_contra out
  have hi : M.Indep (rem p x) := (h (p x)).subset sdiff_subset
  apply b
  refine ⟨fun e => out (M.mem_closure_of_mem (X := rem p x) ⟨e.symm,ne⟩ hi.subset_ground),
    eq, hi.insert_indep_iff.mpr (.inl ⟨ground h y,out⟩)⟩

theorem no_move [Fintype α] (h : Good M p)
    (none : ¬ ∃ k s f, Move (arc p c k (replies M p)) s f) : Good M c := by
  classical
  intro j
  refine (indep_iff_forall_subset_not_isCircuit (fun x _ => ground h x)).mpr ?_
  intro C sub hc
  apply none
  refine ⟨j,?_⟩
  apply live_move (fun _ a => a.1 rfl)
  refine ⟨C,hc.nonempty,?_⟩
  intro x hx
  by_contra no
  have hh : C \ {x} ⊆ M.closure (rem p x) := by
    intro y hy
    exact blocked h hy.2 (k := j) (c := c) ⟨sub hx,sub hy.1⟩ (fun a => no ⟨y,hy.1,a⟩)
  exact (h (p x)).notMem_closure_sdiff_of_mem (show x ∈ {z | p z = p x} from rfl)
    (closure_subset_closure_of_subset_closure hh (hc.mem_closure_sdiff_singleton_of_mem hx))

theorem transfer (h : Good M p) {s : Set α} {f : Equiv.Perm α}
    (m : Move (arc p c k (replies M p)) s f) : Good M (p ∘ f) := by
  intro j
  refine (indep_iff_forall_subset_not_isCircuit (fun x _ => ground h x)).mpr ?_
  intro C sub hc
  have slot (x : α) (hx : x ∈ C) : p (f x) = j := sub hx
  by_cases hit : ∃ y ∈ C, y ∈ s
  · obtain ⟨y,hy,ys⟩ := hit
    have a := m.edge y ys
    have out : y ∉ M.closure (rem p (f y)) :=
      ((show M.Indep (rem p (f y)) from (h _).subset sdiff_subset).insert_indep_iff.mp
        a.2.2).resolve_right (fun e => a.1 (show p y = p (f y) from e.1).symm) |>.2
    apply out
    refine closure_subset_closure_of_subset_closure ?_ (hc.mem_closure_sdiff_singleton_of_mem hy)
    intro z hz
    have eq : p (f z) = p (f y) := (slot z hz.1).trans (slot y hy).symm
    by_cases zs : z ∈ s
    · have b := m.edge z zs
      apply blocked h (k := k) (c := c) _ ⟨a.2.1.1,b.2.1.2⟩ (fun r => hz.2 (m.unique y ys z zs r))
      exact fun e => b.1 (eq.trans (congrArg p e.symm))
    · refine M.mem_closure_of_mem ?_ ?_
      · exact ⟨(congrArg p (m.fixed z zs).symm).trans eq,
          fun e => zs ((show z = f y from e).symm ▸ m.inside y ys)⟩
      · exact fun z _ => ground h z
  · apply hc.not_indep
    apply (h j).subset
    intro z hz
    exact (congrArg p (m.fixed z (fun zs => hit ⟨z,hz,zs⟩)).symm).trans (slot z hz)

end Paint
