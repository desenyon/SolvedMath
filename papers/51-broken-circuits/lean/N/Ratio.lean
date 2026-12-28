module
public import N.Upper

@[expose] public section
noncomputable section
namespace Binary
open Module Set
open scoped Classical

variable {m d g k : ℕ}

theorem low_tail (h : Range d g m) (t : ℕ) (u : 2*t+g ≤ d) :
    m * (1+vol d t) ≤ 2^d := by
  have a := h.eight
  have z := h.big
  have b := h.below
  have dp : 0 < d := by omega
  have A : 2*m*vol d t ≤ 2^d := by
    apply le_of_mul_le_mul_left _ dp
    calc
      _ = vol d t * (2*m*d) := by ring
      _ ≤ vol d t * g^2 := Nat.mul_le_mul_left _ h.quad
      _ ≤ d*2^d := tail_count d t g u
  have c : 1 ≤ vol d t := by
    have r := Finset.single_le_sum (s:=Finset.range (t+1)) (f:=Nat.choose d)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos t))
    rw [Nat.choose_zero_right] at r
    exact r
  exact le_trans (by nlinarith : m*(1+vol d t) ≤ 2*m*vol d t) A

theorem necessary (h : Range d g m) (w : OrderedCover (geom (Space d)) k) :
    2*(m-1)*2^d ≤ (m+1)*d*k := by
  let t := (d-g)/2
  have f := h.below
  have a : 2*t+g ≤ d := by unfold t;omega
  have b : t < d := by unfold t;omega
  have x := low_tail h t a
  have y := Nat.mul_le_mul_left m (profile w b)
  have u : 2*m*(d-(t+1)) ≤ (m+1)*d := by
    have z := h.low
    have l : 2*(d-(t+1)) ≤ d+g := by unfold t;omega
    have r := Nat.mul_le_mul_left m l
    nlinarith
  have v := Nat.mul_le_mul_right k u
  have p : 1 ≤ m := by have := h.big;omega
  have z : (m-1)*2^d + 2^d = m*2^d := by rw [Nat.sub_mul,one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ p)]
  nlinarith

theorem ratio (h : Range d g m) (w : OrderedCover (geom (Space d)) k) :
    2*(m-1)^2*budget d (d-g) ≤ (m+1)^2*k := by
  have a := h.below
  have dp : 0 < d := by omega
  apply le_of_mul_le_mul_left _ dp
  calc
    _ = (2*(m-1)) * ((m-1)*d*budget d (d-g)) := by ring
    _ ≤ (2*(m-1)) * ((m+1)*2^d) := Nat.mul_le_mul_left _ (budget_size h)
    _ = (m+1) * (2*(m-1)*2^d) := by ring
    _ ≤ (m+1) * ((m+1)*d*k) := Nat.mul_le_mul_left _ (necessary h w)
    _ = _ := by ring
