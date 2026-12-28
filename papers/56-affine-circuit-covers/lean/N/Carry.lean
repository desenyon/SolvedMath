module
public import N.Digit

@[expose] public section
noncomputable section
namespace Lines
open Set Submodule Module
open scoped Classical

variable {K : Type} [Field K] {d b : ℕ} {z : 0 < b}

def radix (d : ℕ) := 2^(d+2)
theorem gap (d : ℕ) : d+1 < radix d :=
  lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self

def family (w : ι → Pt d K → K) (z : 0 < b) (p : ι × Digit d b z) :=
  piece K p.2 * (w p.1)^b

theorem carry [CharP K 2] (e : b = radix d) (w : ι → Pt d K → K)
    (j : Digit d b z) {f} (h : f ∈ span K (range w)) :
    piece K j * f^b ∈ span K (range (family w z)) := by
  induction h using Submodule.span_induction with
  | mem g m =>
    obtain ⟨i,rfl⟩ := m
    exact subset_span (mem_range_self (i,j))
  | zero => simp [ne_of_gt z]
  | add g t _ _ a c =>
    have u : (g+t)^b = g^b + t^b := by
      ext p
      simp only [Pi.pow_apply,Pi.add_apply,e,radix,add_pow_char_pow]
    rw [u,mul_add]
    exact add_mem a c
  | smul a g _ t =>
    have u : piece K j * (a • g)^b = (a^b) • (piece K j * g^b) := by
      ext p
      simp [mul_pow]
      ring
    rw [u]
    exact smul_mem _ _ t

theorem step [CharP K 2] (e : b = radix d) (w : ι → Pt d K → K) (z : 0 < b)
    (g : Pt d K → K) (h : ∀ j : Powers d, weight j ≤ d → mono K j * g ∈ span K (range w))
    {u : Pt d K → K} (l : low (d*b) u) :
    u * g^b ∈ span K (range (family w z)) := by
  unfold low at l
  induction l using Submodule.span_induction with
  | mem x m =>
    obtain ⟨k,t,rfl⟩ := m
    have a : d+1 < b := e.symm ▸ gap d
    rw [split a t z,mul_assoc,←mul_pow]
    exact carry e w _ (h _ (reduce t z))
  | zero => simp
  | add x y _ _ p q => rw [add_mul]; exact add_mem p q
  | smul r x _ p => rw [smul_mul_assoc]; exact smul_mem _ _ p

theorem compress (K : Type) [Field K] [CharP K 2] (d b : ℕ) (e : b = radix d) (s : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → Pt d K → K),
      Fintype.card ι = (d+1)^(d+1) * (b^(d+1)-1)^s ∧
      ∀ f : Pt d K → K, low d f → ∀ k : Powers d, weight k ≤ d →
        mono K k * f^(b^s-1) ∈ span K (range w) := by
  have z : 0 < b := lt_trans (Nat.zero_lt_succ _) (e.symm ▸ gap d)
  induction s with
  | zero =>
    obtain ⟨ι,fi,w,u,p⟩ := init K d
    refine ⟨ι,fi,w,by simp [u],fun f _ k t => ?_⟩
    simpa using p k t
  | succ s ih =>
    obtain ⟨ι,fi,w,u,p⟩ := ih
    refine ⟨ι × Digit d b z,inferInstance,family w z,?_,?_⟩
    · rw [Fintype.card_prod,u,number,pow_succ (b^(d+1)-1),mul_assoc]
    intro f a k t
    have v : b^(s+1)-1 = (b-1)+(b^s-1)*b := by
      have r : 0 < b^s := pow_pos z _
      rw [pow_succ,Nat.sub_mul,one_mul]
      have l := Nat.le_mul_of_pos_left b r
      omega
    rw [v,pow_add,pow_mul,←mul_assoc]
    apply step e w z _ (p f a)
    have h := low_mul (basic (K := K) t) (low_pow a (b-1))
    rw [Nat.mul_sub,mul_one,show d+(d*b-d) = d*b from Nat.add_sub_of_le
      (Nat.le_mul_of_pos_right d z)] at h
    exact h
