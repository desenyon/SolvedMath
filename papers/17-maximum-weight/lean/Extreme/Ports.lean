module
public import Extreme.Address

@[expose] public section
noncomputable section
namespace Extreme
open Finset

inductive Port | start | left | right | stop deriving DecidableEq
open Port
instance : Fintype Port := ⟨{start,left,right,stop},fun p => by cases p <;> simp⟩

def order : Port → ℕ | start => 0 | left => 1 | right => 2 | stop => 3

variable {k B m : ℕ}
def tag (B t : ℕ) : Port → Tag B
  | start => .inl t
  | left => .inr false
  | right => .inr true
  | stop => .inl ((t:ZMod B) + 1)

def tags (B t : ℕ) : Port → Finset (Tag B)
  | start => {tag B t start}
  | left => {tag B t start,tag B t left}
  | right => {tag B t start,tag B t right}
  | stop => {tag B t left,tag B t right,tag B t stop}

def localPorts : Port → Finset Port
  | start => {start}
  | left => {start,left}
  | right => {start,right}
  | stop => {left,right,stop}

theorem before {a b : Port} (h : a ∈ localPorts b) : a = b ∨ order a < order b := by
  cases a <;> cases b <;> simp_all [localPorts,order]

theorem seen [Fact (1 < B)] (t : ℕ) (a b : Port) :
    tag B t a ∈ tags B t b ↔ a ∈ localPorts b := by
  have hn : (t:ZMod B) + 1 ≠ t := by simp
  have hn' := Ne.symm hn
  cases a <;> cases b <;> simp [tag,tags,localPorts,hn,hn']

abbrev Places (B m : ℕ) := Fin (B^m) × Port

namespace Alphabet
variable (A : Alphabet k B)

def active (p : Places B m) : Finset (Var k B m) :=
  (A.addr m p.1.val).disjSum {tag B p.1.val p.2}

def area (m t : ℕ) (b : Port) :=
  if b = start then A.addr m (t-1) ∪ A.addr m t else A.addr m t

def probe (m t : ℕ) (b : Port) :=
  (A.area m t b).disjSum (tags B t b)

theorem hit (u : Fin (B^m)) (t : ℕ) (a b : Port) :
    A.active (u,a) ⊆ A.probe m t b ↔
    A.addr m u.val ⊆ A.area m t b ∧ tag B u.val a ∈ tags B t b := by
  simp [active,probe,disjSum_subset]

variable [Fact (1 < B)]

theorem entering (u : Fin (B^m)) (t : ℕ) (ht : t < B^m) (a : Port) :
    A.active (u,a) ⊆ A.probe m t start ↔
      (u.val = t ∧ a = start) ∨ (u.val+1 = t ∧ a = stop) := by
  have hb : 0 < B := Nat.zero_lt_of_lt (Fact.out (p:=1 < B))
  rw [A.hit]
  simp only [area,ite_true,tags,mem_singleton]
  constructor
  · rintro ⟨h,he⟩
    cases t with
    | zero =>
      simp only [Nat.zero_sub,union_idempotent] at h
      have hu := A.single hb ht u.isLt h
      rw [hu] at he
      have hs := (seen 0 a start (B:=B)).mp (by simpa [tags] using he)
      exact Or.inl ⟨hu,by simpa [localPorts] using hs⟩
    | succ t =>
      rw [Nat.succ_sub_one] at h
      obtain ⟨hp,hn⟩ := A.pair hb ht u.isLt h
      cases a with
      | start => exact Or.inl ⟨hn (Sum.inl.inj he),rfl⟩
      | left | right => contradiction
      | stop =>
        have hh : (u.val:ZMod B)+1 = ↑(t+1:ℕ) := Sum.inl.inj he
        rw [Nat.cast_add,Nat.cast_one] at hh
        exact Or.inr ⟨congrArg Nat.succ (hp (add_right_cancel hh)),rfl⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨subset_union_right,rfl⟩
    · rw [Nat.add_sub_cancel]
      exact ⟨subset_union_left,by simp [tag]⟩

theorem internal (u : Fin (B^m)) (t : ℕ) (ht : t < B^m) (a b : Port) (hn : b ≠ start) :
    A.active (u,a) ⊆ A.probe m t b ↔ u.val = t ∧ a ∈ localPorts b := by
  have hb : 0 < B := Nat.zero_lt_of_lt (Fact.out (p:=1 < B))
  rw [A.hit,area,ite_eq_right hn]
  constructor
  · rintro ⟨h,hh⟩
    have he := A.single hb ht u.isLt h
    exact ⟨he,(seen _ _ _).mp (by rwa [he] at hh)⟩
  · rintro ⟨rfl,h⟩
    exact ⟨Subset.rfl,(seen _ _ _).mpr h⟩

omit [Fact (1 < B)] in
theorem active_size (p : Places B m) : (A.active p).card = m*k+1 := by
  simp [active,card]

theorem diag (i : Places B m) : A.active i ⊆ A.probe m i.1.val i.2 := by
  rcases i with ⟨u,b⟩
  by_cases hb : b = start
  · subst b
    exact (A.entering u _ u.isLt _).mpr (.inl ⟨rfl,rfl⟩)
  exact (A.internal u _ u.isLt _ b hb).mpr ⟨rfl,by cases b <;> simp [localPorts]⟩

def rank (p : Places B m) := 4*p.1.val+order p.2

theorem earlier (i j : Places B m) (h : A.active i ⊆ A.probe m j.1.val j.2) :
    i = j ∨ rank i < rank j := by
  rcases i with ⟨u,a⟩
  rcases j with ⟨v,b⟩
  by_cases hb : b = start
  · subst b
    rcases (A.entering u _ v.isLt a).mp h with ⟨hu,rfl⟩|⟨hu,rfl⟩
    · exact .inl (by rw [Fin.ext hu])
    · right
      simp only [rank,order]
      omega
  obtain ⟨hu,ha⟩ := (A.internal u _ v.isLt a b hb).mp h
  rw [Fin.ext hu]
  rcases before ha with rfl|hl
  · exact .inl rfl
  · exact .inr (Nat.add_lt_add_left hl _)

def scheme (m : ℕ) : Scheme (Var k B m) (Places B m) (m*k+1) :=
  ⟨A.active,fun j => A.probe m j.1.val j.2,rank,A.active_size,A.diag,A.earlier⟩

end Alphabet
end Extreme
