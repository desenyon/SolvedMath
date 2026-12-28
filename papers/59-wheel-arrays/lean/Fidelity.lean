module
public import Wheels

@[expose] public section
namespace Independent
open Set

variable {m : ℕ}
abbrev HubWheel (m : ℕ) := Option (Bool × ZMod m)
abbrev Label (m : ℕ) := Bool × Bool × ZMod m

def endpoints : Label m → HubWheel m × HubWheel m
  | (false,false,i) => (some (false,i),some (true,i))
  | (false,true,i) => (some (false,i),some (true,i+1))
  | (true,b,i) => (none,some (b,i))

def spanning (S : Set (Label m)) :=
  S.ncard + 1 = Nat.card (HubWheel m) ∧
  ∀ U : Set (HubWheel m), U.Nonempty → U ≠ univ →
    ∃ e ∈ S, ¬ ((endpoints e).1 ∈ U ↔ (endpoints e).2 ∈ U)

def options (a b : Bool) : Set (Label m) :=
  {e | (∃ k, e = (false,a,k)) ∨ (∃ k, e = (true,b,k))}

def admits (R C : Finset (Fin (2*m))) :=
  ∃ f : Fin (2*m) → Fin (2*m) → Label m,
    (∀ i j, f i j ∈ options (decide (i ∈ R)) (decide (j ∈ C))) ∧
    (∀ i, spanning (range (f i))) ∧ (∀ j, spanning (range fun i => f i j))

theorem same (e : Label m) : endpoints e = Shift.ends e := by
  obtain ⟨a,b,i⟩ := e
  cases a <;> cases b <;> simp [endpoints,Shift.ends,Shift.digit]

theorem cuts [NeZero m] (S : Set (Label m)) : spanning S ↔ Shift.tree S := by
  have size : Nat.card (HubWheel m) = 2*m+1 := by
    simp [Nat.card_eq_fintype_card,HubWheel,ZMod.card]
  unfold spanning Shift.tree
  rw [size,Nat.add_right_cancel_iff]
  simp only [same]
  constructor
  · rintro ⟨n,b⟩
    refine ⟨?_,n⟩
    intro F h g v t
    obtain ⟨e,u,x⟩ := b {a | F a} ⟨v,t⟩ (fun p => h (show none ∈ {a | F a} by rw [p]; trivial))
    exact x (g e u)
  rintro ⟨h,n⟩
  refine ⟨n,?_⟩
  intro U ne proper
  by_contra! k
  by_cases o : none ∈ U
  · apply proper
    exact eq_univ_of_forall fun v => by
      by_contra f
      exact h (fun a => a ∉ U) (not_not.mpr o) (fun e u => not_congr (k e u)) v f
  obtain ⟨v,t⟩ := ne
  exact h (fun a => a ∈ U) o k v t

def flag (R C : Finset (Fin (2*m))) : Shift.Types m :=
  fun b i => if b then decide (i ∈ C) else decide (i ∈ R)

theorem allowed (R C : Finset (Fin (2*m))) (i j : Fin (2*m)) :
    @options m (decide (i ∈ R)) (decide (j ∈ C)) = Shift.palette (flag R C) (i,j) := by
  ext ⟨d,v,z⟩
  cases d <;> simp [options,Shift.palette,Shift.loc,flag]

theorem configuration [NeZero m] (R C : Finset (Fin (2*m))) :
    admits R C ↔ ∃ f, Shift.valid (flag R C) f := by
  constructor
  · rintro ⟨f,c,x,y⟩
    refine ⟨fun p => f p.1 p.2,fun p => ?_,?_⟩
    · simp_rw [allowed] at c
      exact c _ _
    intro d i
    cases d
    · exact (cuts _).mp (x i)
    exact (cuts _).mp (y i)
  rintro ⟨f,c,z⟩
  refine ⟨fun i j => f (i,j),fun i j => ?_,fun i => (cuts _).mpr (z false i),
    fun j => (cuts _).mpr (z true j)⟩
  rw [allowed]
  exact c _

theorem criterion (m : ℕ) (hm : 2 ≤ m) (R C : Finset (Fin (2*m))) :
    (∀ i j : Fin (2*m),
      spanning (@options m (decide (i ∈ R)) (decide (j ∈ C)))) ∧
    (admits R C ↔ m ∣ R.card * C.card) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨all,h⟩ := Shift.wheel (flag R C)
  constructor
  · intro i j
    rw [allowed,cuts]
    exact all _
  rw [configuration,h]
  simp [Shift.marked,flag]
