module
public import N.Wheel

@[expose] public section
namespace Shift
open Function Set

abbrev I (m : ℕ) := Fin (2*m)
abbrev Cell (m : ℕ) := I m × I m
abbrev Types (m : ℕ) := Bool → I m → Bool

variable {m : ℕ} [NeZero m]

def make (d : Bool) (i j : I m) : Cell m := if d then (j,i) else (i,j)
def loc (d : Bool) (p : Cell m) := if d then p.2 else p.1
def palette (T : Types m) (p : Cell m) : Set (Edge m) :=
  {e | e.2.1 = T e.1 (loc e.1 p)}

def fits (T : Types m) (f : Cell m → Edge m) := ∀ p, f p ∈ palette T p

def valid (T : Types m) (f : Cell m → Edge m) :=
  fits T f ∧ ∀ d i, tree (range fun j => f (make d i j))

omit [NeZero m] in
theorem coord (T : Types m) {p : Cell m} (e : Edge m) (h : e ∈ palette T p) (d : Bool) :
    localType d (T d (loc d p)) e := by
  rintro rfl
  exact h

omit [NeZero m] in
theorem along {T : Types m} {f} (h : fits T f) (d : Bool) (i : I m) :
    ∀ e ∈ range (fun j => f (make d i j)), localType d (T d i) e := by
  rintro _ ⟨j,rfl⟩
  simpa [show loc d (make d i j) = i by cases d <;> rfl] using coord T _ (h (make d i j)) d

theorem of_full {α : Type} [Fintype α] (card : Fintype.card α = 2*m)
    {f : α → Edge m} (d u : Bool) (l : ∀ e ∈ range f, localType d u e)
    (h : Surjective (fun j => port d u (f j))) : tree (range f) := by
  constructor
  · apply connected d u
    · intro j
      obtain ⟨i,k⟩ := h (d,j)
      have g := (Prod.mk.inj k).1
      have a := l _ (mem_range_self i) g
      have b := (Prod.mk.inj k).2
      simp only [g,↓reduceIte] at b
      exact ⟨i,Prod.ext g (Prod.ext a b)⟩
    intro j
    obtain ⟨i,v⟩ := h (!d,j)
    exact ⟨_,mem_range_self i,v⟩
  have g := ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨h,by simp [Port,card,ZMod.card]⟩).1
  rw [ncard_range_of_injective (show Injective f from fun _ _ e => g (congrArg _ e)),
    Nat.card_eq_fintype_card,card]

theorem list_tree (T : Types m) (p : Cell m) : tree (palette T p) := by
  let g : Port m → Edge m := fun z => (z.1,T z.1 (loc z.1 p),z.2)
  have eq : palette T p = range g := by
    ext ⟨b,u,i⟩
    simp [palette,g,eq_comm]
  rw [eq]
  apply of_full (by simp [Port,ZMod.card]) false (T false p.1)
  · rw [←eq]
    exact fun e h => coord _ _ h false
  rintro ⟨d,k⟩
  cases d
  · exact ⟨(false,k),rfl⟩
  exact ⟨(true,k + digit m (T false p.1 && T true p.2)),by simp [g,port,idx,loc]⟩

theorem by_ports {T : Types m} {f} (h : fits T f)
    (cover : ∀ d i, Surjective fun j => port d (T d i) (f (make d i j))) : valid T f :=
  ⟨h,fun d i => of_full (by simp [I]) d (T d i) (along h d i) (cover d i)⟩

omit [NeZero m] in
theorem no_repeat {T : Types m} {f} (h : valid T f) (d : Bool) (i : I m) :
    Injective (fun j => f (make d i j)) := by
  rw [←Set.injOn_univ]
  refine injOn_of_ncard_image_eq ?_ (toFinite _)
  rw [image_univ,(h.2 d i).2]
  simp [I]

theorem forced {T : Types m} {f} (h : valid T f) (d : Bool) (i : I m) (z : ZMod m) :
    ∃ j, f (make d i j) = (d,T d i,z) := by
  let s : Cell m → Bool × I m × ZMod m := fun p => ((f p).1,loc (f p).1 p,(f p).2.2)
  have lab (p) : f p = ((s p).1,T (s p).1 (s p).2.1,(s p).2.2) :=
    Prod.ext rfl (Prod.ext (h.1 p) rfl)
  have id (b) (p : Cell m) : make b (loc b p) (loc (!b) p) = p := by cases b <;> rfl
  have inj : Injective s := by
    intro p q e
    let b := (f p).1
    have a : loc b p = loc b q := by
      have u := congrArg Prod.fst e
      have v := congrArg (fun t => t.2.1) e
      change (f p).1 = (f q).1 at u
      change loc (f p).1 p = loc (f q).1 q at v
      rw [←u] at v
      exact v
    have eq : f p = f q := (lab p).trans (by rw [e,←lab q])
    have c : loc (!b) p = loc (!b) q := by
      apply no_repeat h b (loc b p)
      dsimp only; rw [id,a,id,eq]
    exact (id b p).symm.trans (by rw [a,c,id])
  obtain ⟨p,v⟩ := ((Fintype.bijective_iff_injective_and_card s).mpr
    ⟨inj,by simp [Cell,I,ZMod.card,mul_comm,mul_left_comm]⟩).2 (d,i,z)
  have a := lab p
  rw [v] at a
  have t := congrArg Prod.fst v
  have u := congrArg (fun w => w.2.1) v
  change (f p).1 = d at t
  change loc (f p).1 p = i at u
  rw [t] at u
  exact ⟨loc (!d) p,by rw [←u,id,a];rw [u]⟩

theorem onto {T : Types m} {f} (h : valid T f) (d : Bool) (i : I m) :
    Bijective (fun j => port d (T d i) (f (make d i j))) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,by simp [I,Port,ZMod.card]⟩
  rintro ⟨a,v⟩
  by_cases e : a = d
  · obtain ⟨j,t⟩ := forced h d i v
    exact ⟨j,by simp [t,port,e]⟩
  have r : a = !d := by cases a <;> cases d <;> simp_all
  obtain ⟨_,⟨j,rfl⟩,q⟩ := find d _ (along h.1 d i) (h.2 d i).1 v
  exact ⟨j,r.symm ▸ q⟩
