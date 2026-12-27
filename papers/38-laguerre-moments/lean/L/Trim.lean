module
public import L.Decode
@[expose] public section
namespace Lag.Pack
open Finset

def scale : ℕ := 2^42
def bias : ℕ := 2^70
def big : ℕ := 2^112
def limit : ℕ := 2^55

theorem scale_pos : 0 < scale := by decide
theorem big_eq : big = bias * scale := by decide
theorem big_room : 2*big < base := by decide
theorem bias_room : 2*bias < base := by decide
theorem room : 2*limit < bias := by decide
theorem square_room : limit^2 < big := by decide

def dropLow (x : ℕ) : ℕ := (x - (x &&& pad (scale-1))) / scale

theorem drop_eq {f : ℕ → ℕ} (hf : ∀ i < width, f i < base) :
    dropLow (digits f) = digits (fun i => f i/scale) := by
  rw [dropLow,pad_eq,digits_and hf (fun _ _ => by decide)]
  simp_rw [low_mod (K:=scale) ⟨42,rfl⟩]
  rw [digits_sub (fun _ _ => Nat.mod_le _ _)]
  have e : digits (fun i => f i - f i % scale) = scale * digits (fun i => f i/scale) := by
    rw [digits_scale]
    exact digits_congr fun i _ => by have h := Nat.mod_add_div (f i) scale;omega
  rw [e,Nat.mul_div_cancel_left _ scale_pos]

variable (l : ℕ → Prop) [DecidablePred l]

def mask (l : ℕ → Prop) [DecidablePred l] : ℕ :=
  digits (fun i => if l i then base-1 else 0)
def select (l : ℕ → Prop) [DecidablePred l] (x : ℕ) := x &&& mask l
def retain (l : ℕ → Prop) [DecidablePred l] (f : Family) : Family := fun i =>
  if l i then f i else 0
def trim (l : ℕ → Prop) [DecidablePred l] (f : Family) : Family := fun i =>
  retain l f i / (scale:ℤ)
def compress (l : ℕ → Prop) [DecidablePred l] (x : ℕ) :=
  dropLow (select l x + (pad big - select l (pad big)))
def waste (l : ℕ → Prop) [DecidablePred l] (x : ℕ) :=
  let z := abspack big x
  (z - select l z) % (base-1)

theorem select_eq {f : ℕ → ℕ} (hf : ∀ i < width, f i < base) :
    select l (digits f) = digits (fun i => if l i then f i else 0) := by
  rw [select,mask,digits_and hf (by intro i _;split <;> decide)]
  apply digits_congr
  intro i hi
  split
  · exact Nat.and_two_pow_sub_one_of_lt_two_pow (hf i hi)
  · exact Nat.and_zero _

theorem retain_mass (f : Family) : mass (retain l f) ≤ mass f := by
  apply sum_le_sum
  intro i _
  simp only [retain]
  split <;> simp

theorem discard_mass (f : Family) : mass (f-retain l f) ≤ mass f := by
  apply sum_le_sum
  intro i _
  simp only [Pi.sub_apply,retain]
  split <;> simp

variable {f : Family}

theorem waste_eq (hf : mass f < big) :
    waste l (chart big f) = mass (f - retain l f) := by
  have h := abs_eq (K:=big) ⟨112,rfl⟩ big_room hf
  have ht : ∀ i < width, (f i).natAbs < base := by
    intro i hi
    exact ((digit_bound hi).trans_lt hf).trans (by decide)
  simp only [waste,h,select_eq l ht]
  rw [digits_sub (by intro i _;split <;> simp)]
  have he : digits (fun i => (f i).natAbs - (if l i then (f i).natAbs else 0)) =
      digits (fun i => ((f-retain l f) i).natAbs) := by
    apply digits_congr
    intro i _
    simp only [Pi.sub_apply,retain]
    split <;> simp
  rw [he]
  exact digits_mod _ (((discard_mass l f).trans_lt hf).trans (by decide))

theorem compress_eq (hf : mass f < big) :
    compress l (chart big f) = chart bias (trim l f) := by
  have h : select l (chart big f) + (pad big - select l (pad big)) =
      chart big (retain l f) := by
    rw [chart,select_eq l (up_bound big_room hf),pad_eq,select_eq l (fun _ _ => by decide),
      digits_sub (by intro i _;split <;> simp),digits_add,chart]
    apply digits_congr
    intro i _
    simp only [retain]
    split <;> simp [up]
  rw [compress,h,chart,drop_eq (up_bound big_room ((retain_mass l f).trans_lt hf)),chart]
  apply digits_congr
  intro i hi
  simp only [trim,up]
  have hn := (digit_bound (f:=retain l f) hi).trans_lt ((retain_mass l f).trans_lt hf)
  unfold big bias scale at *
  norm_num at *
  omega

theorem trim_support (f : Family) : Supported l (trim l f) := by
  intro i _ h
  by_contra hn
  simp [trim,retain,hn] at h

theorem trim_mass (hf : mass f ≤ limit^2) : mass (trim l f) < bias := by
  have h : mass (trim l f) * scale ≤ mass (retain l f) + width*scale := by
    unfold mass
    rw [sum_mul,show width*scale = ∑ _i ∈ range width, scale by simp,←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    simp only [trim]
    unfold scale
    norm_num
    omega
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le scale)
  exact h.trans_lt ((Nat.add_le_add_right ((retain_mass l f).trans hf) _).trans_lt (by decide))

theorem round_mass (f : Family) :
    mass (fun i => retain l f i - (scale:ℤ) * trim l f i) ≤ width*scale := by
  rw [show width*scale = ∑ _i ∈ range width, scale by simp]
  apply sum_le_sum
  intro i _
  simp only [trim]
  unfold scale
  norm_num
  omega
end Lag.Pack
