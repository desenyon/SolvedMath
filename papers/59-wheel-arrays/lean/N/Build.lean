module
public import N.Sort

@[expose] public section
namespace Shift
open Function

variable {m g h : ℕ} [NeZero m] [NeZero g] [NeZero h]
variable (r : Bool → ZMod g → Bool) (c : Bool → ZMod h → Bool)

def rev (b : Bool) (x : ZMod h) := !(c b x)

def place (m : ℕ) (i j : Side g h) : Edge m :=
  if i.1 = j.1 then (true, c j.1 j.2.1, tile m r c i j)
  else (false, r i.1 i.2.2, tile m r (rev c) i j - digit m (flag r (rev c) i j))

theorem across (e : m = h*g) (i : Side g h) :
    Surjective fun j => port false (r i.1 i.2.2) (place r c m i j) := by
  rintro ⟨b,k⟩
  cases b
  · obtain ⟨t,a⟩ := (row e r (rev c) i (!i.1)).2 k
    refine ⟨(!i.1,t),?_⟩
    simp only [place,show i.1 ≠ (!i.1) by simp,↓reduceIte,port]
    exact Prod.ext rfl a
  obtain ⟨t,a⟩ := (row e r c i i.1).2 k
  refine ⟨(i.1,t),?_⟩
  simp only [place,↓reduceIte,port,idx,Bool.true_eq_false]
  exact Prod.ext rfl a

theorem along_col (e : m = h*g) (j : Side g h) :
    Surjective fun i => port true (c j.1 j.2.1) (place r c m i j) := by
  rintro ⟨b,k⟩
  cases b
  · obtain ⟨t,a⟩ := (col e r (rev c) j (!j.1)).2 k
    exact ⟨(!j.1,t),by simp [place,port,idx,flag,rev,a]⟩
  obtain ⟨t,a⟩ := (col e r c j j.1).2 k
  exact ⟨(j.1,t),by simp [place,port,a]⟩

theorem suffice (T : Types m) (d : m ∣ (marked (T false)).card * (marked (T true)).card) :
    ∃ f, valid T f := by
  obtain ⟨l,k,lp,kp,e,a,b⟩ := split m _ _ (NeZero.pos _) d
  have : NeZero l := ⟨lp.ne'⟩
  have : NeZero k := ⟨kp.ne'⟩
  obtain ⟨A,B,u,v,x,y⟩ := arrange e T a b
  let f := fun p : Cell m => place u v m (A p.1) (B p.2)
  refine ⟨f,by_ports ?_ ?_⟩
  · intro p
    simp only [f,palette,Set.mem_ofPred_eq,place]
    split
    · exact (y p.2).symm
    exact (x p.1).symm
  intro d i
  cases d
  · rw [x]
    exact (across u v e (A i)).comp B.surjective
  rw [y]
  exact (along_col u v e (B i)).comp A.surjective
