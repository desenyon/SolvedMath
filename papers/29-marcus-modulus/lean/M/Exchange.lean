module
public import M.Plan

@[expose] public section
noncomputable section
namespace Modulus
open Equiv Finset Real
variable {I : Type} [Fintype I] [LinearOrder I]

namespace Law
variable (L : Law I)

def moved (i : I) := 1-L.p i i
def excess (i j : I) := 2*L.p i j-L.moved i
def swapP (i j : I) := L.pair i j j i
def fixedP (i j : I) := L.pair i j i j

structure Regular : Prop where
  sym : ∀ i j, L.p i j = L.p j i
  interior : ∀ i, 0 < L.moved i ∧ L.moved i < 1
  compare : ∀ {i j}, i ≠ j → L.swapP i j ≤ L.fixedP i j
  four : ∀ {i j}, i ≠ j → L.fixedP i j + 3*L.swapP i j ≤ 1

theorem pair_sym (i j x y : I) : L.pair i j x y = L.pair j i y x := by
  apply L.congr_avg
  intro σ
  simp [and_comm]

theorem swap_sym (i j : I) : L.swapP i j = L.swapP j i := L.pair_sym _ _ _ _

theorem swap_nn (i j : I) : 0 ≤ L.swapP i j := by
  unfold swapP pair
  rw [←L.avg_const 0]
  apply L.mono
  intro σ
  split <;> norm_num [avg_const]

theorem p_le {i j : I} (e : i ≠ j) : L.p i j ≤ L.moved i := by
  unfold moved
  rw [←L.avg_const 1]
  unfold p
  rw [←L.avg_sub]
  apply L.mono
  intro σ
  by_cases h : σ i = j
  · simp [h,e.symm]
  · by_cases g : σ i = i <;> simp [h,g,e]

theorem bound_unions {i j : I} (e : i ≠ j) :
    L.p i j + L.p j i + L.p j j - L.fixedP i j ≤ L.moved i + L.swapP i j := by
  unfold moved
  rw [←L.avg_const 1]
  simp only [fixedP,swapP,p,pair]
  rw [←L.avg_sub,←L.avg_add,←L.avg_add,←L.avg_sub,←L.avg_add]
  apply L.mono
  intro σ
  by_cases h : σ i = i
  · have f := (σ.injective.ne e).symm
    rw [h] at f
    simp [h,e,f]
  · by_cases f : σ j = j
    · have g := σ.injective.ne e
      rw [f] at g
      simp [h,f,g,e.symm]
    · by_cases g : σ i = j <;> by_cases t : σ j = i <;> norm_num [h,f,g,t,e,e.symm]

theorem bound_three {i j k : I} (e : i ≠ j) (f : i ≠ k) (g : j ≠ k) :
    L.p i j + L.p j i + L.swapP i k ≤ L.moved i + L.swapP i j := by
  unfold moved
  rw [←L.avg_const 1]
  simp only [swapP,p,pair]
  rw [←L.avg_sub,←L.avg_add,←L.avg_add,←L.avg_add]
  apply L.mono
  intro σ
  by_cases h : σ i = i
  · have r := (σ.injective.ne e).symm
    rw [h] at r
    simp [h,e,f,r]
  · by_cases u : σ i = k
    · by_cases v : σ k = i
      · have r := σ.injective.ne g
        rw [v] at r
        simp [u,v,r,g.symm,f.symm]
      · by_cases r : σ j = i <;> norm_num [h,u,v,r,g.symm,f.symm]
    · by_cases r : σ j = i <;> by_cases t : σ i = j <;> norm_num [h,u,r,t,g,e,e.symm,f,f.symm]

theorem fixed_le (i j : I) : L.fixedP i j ≤ L.p j j := by
  apply L.mono
  intro σ
  by_cases h : σ i = i <;> by_cases t : σ j = j <;> simp [h,t]

namespace Regular
variable {L} (R : L.Regular)
include R
theorem quarter {i j : I} (h : i ≠ j) : L.swapP i j ≤ 1/4 := by
  linarith [R.four h,R.compare h]

theorem joint {i j : I} (h : i ≠ j) :
    L.excess i j + L.p j j - L.fixedP i j ≤ L.swapP i j := by
  unfold excess
  linarith [L.bound_unions h,R.sym i j]

theorem small {i j : I} (h : i ≠ j) : L.excess i j ≤ L.swapP i j := by
  linarith [R.joint h,L.fixed_le i j]

theorem neighbor {i j : I} (h : i ≠ j) : 3*L.excess i j ≤ L.moved j := by
  unfold moved
  linarith [R.four h,R.joint h,R.small h]

theorem half {i j : I} (h : i ≠ j) : L.p i j ≤ 1/2 := by
  have e := R.joint h
  unfold excess moved at e
  linarith [R.compare h,L.fixed_le j i,L.fixed_le i j,
    show L.fixedP j i = L.fixedP i j from L.pair_sym _ _ _ _]

theorem other {i j k : I} (e : i ≠ j) (f : i ≠ k) (g : j ≠ k) :
    L.excess i j + L.swapP i k ≤ L.swapP i j := by
  unfold excess
  linarith [R.sym i j,L.bound_three e f g]

end Regular
end Law
end Modulus
