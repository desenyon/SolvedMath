module
public import Extreme.Ports

@[expose] public section
noncomputable section
namespace Extreme.Alphabet
open Finset Port Weight
variable {k B m : ℕ} (A : Alphabet k B) [Fact (1 < B)]

def piece (u : Fin (B^m)) : (Var k B m → Bool) → ℝ :=
  mon (A.active (u,start)) - mon (A.active (u,left)) -
    mon (A.active (u,right)) + (2:ℝ) • mon (A.active (u,stop))

def response (m : ℕ) : (Var k B m → Bool) → ℝ :=
  ∑ u : Fin (B^m), ((-2:ℝ)^u.val) • A.piece u

theorem response_mem : A.response m ∈ Poly (Var k B m) (m*k+1) := by
  let P := Poly (Var k B m) (m*k+1)
  have hm (u : Places B m) : mon (A.active u) ∈ P := mon_mem (A.active_size _).le
  apply Submodule.sum_mem
  intro u _
  exact P.smul_mem _ (P.add_mem (P.sub_mem (P.sub_mem (hm _) (hm _)) (hm _))
    (P.smul_mem _ (hm _)))

theorem hide (x : Var k B m → Bool) (hx : x ∈ (A.scheme m).inactive.image pt) :
    A.response m x = 0 := by
  have hz (u : Places B m) : mon (A.active u) x = 0 := (A.scheme m).hide u x hx
  simp [response,piece,Finset.sum_apply,hz]

theorem level (t : Fin (B^m)) (b : Port) (hb : b ≠ start) :
    A.response m (pt (A.probe m t.val b)) = 0 := by
  unfold response
  rw [Finset.sum_apply]
  apply sum_eq_zero
  intro u _
  have h (a) := A.internal u _ t.isLt a b hb
  by_cases hu : u.val = t.val
  · cases b <;> simp [piece,mon_pt,h,hu,localPorts] at hb ⊢
    norm_num
  · simp [piece,mon_pt,h,hu]

theorem cross (u t : Fin (B^m)) :
    A.piece u (pt (A.probe m t.val start)) =
      (if u = t then 1 else 0) + 2 * (if u.val+1 = t.val then 1 else 0) := by
  simp [piece,mon_pt,A.entering u _ t.isLt,Fin.val_inj]

theorem input (t : Fin (B^m)) :
    A.response m (pt (A.probe m t.val start)) = if t.val = 0 then 1 else 0 := by
  unfold response
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,A.cross,mul_add,sum_add_distrib]
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  by_cases ht : t.val = 0
  · simp [ht]
  let v : Fin (B^m) := ⟨t.val-1,by omega⟩
  have hv : v.val + 1 = t.val := by unfold v;simp;omega
  have he (u : Fin (B^m)) : u.val+1 = t.val ↔ u = v :=
    ⟨fun h => Fin.ext (by omega),fun h => h ▸ hv⟩
  simp only [he,sum_ite_eq',mem_univ,ite_true,ite_eq_right ht]
  rw [← hv,pow_succ]
  ring

def readout (m t : ℕ) := (A.addr m t).disjSum {tag B t stop}

theorem last (t : Fin (B^m)) :
    A.response m (pt (A.readout m t.val)) = (-2:ℝ)^t.val*2 := by
  have hb : 0 < B := Nat.zero_lt_of_lt (Fact.out (p:=1 < B))
  have hn : (t.val:ZMod B) ≠ t.val + 1 := by simp
  unfold response
  rw [Finset.sum_apply,sum_eq_single_of_mem t (mem_univ t)]
  · simp [piece,active,mon_pt,readout,disjSum_subset,tag,hn]
  intro u _ hu
  have h : ¬A.addr m u.val ⊆ A.addr m t.val :=
    fun hh => hu (Fin.ext (A.single hb t.isLt u.isLt hh))
  simp [piece,active,mon_pt,readout,disjSum_subset,h]

include A in
theorem amplitude (m : ℕ) :
    Amplifies (Poly (Var k B m) (m*k+1)) (Fintype.card (Idx (Var k B m) (m*k+1)))
      (2^(B^m)) := by
  have hb : 0 < B := Nat.zero_lt_of_lt (Fact.out (p:=1 < B))
  have hn : 0 < B^m := pow_pos hb _
  let z : Fin (B^m) := ⟨0,hn⟩
  let t : Fin (B^m) := ⟨B^m-1,by omega⟩
  refine (A.scheme m).spike A.response_mem A.hide (z,start) ?_ ?_
    (pt (A.readout m t.val)) _ ?_
  · exact (A.input z).trans (ite_eq_left rfl)
  · rintro ⟨u,b⟩ h
    by_cases he : b = start
    · subst b
      have hu : u.val ≠ 0 := fun e => h (by rw [show u = z from Fin.ext e])
      exact (A.input u).trans (ite_eq_right hu)
    exact A.level u b he
  · rw [A.last,abs_mul,abs_pow,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),← pow_succ]
    exact le_of_eq (congrArg _ (by unfold t;simp;omega : B^m = t.val+1))

end Extreme.Alphabet
