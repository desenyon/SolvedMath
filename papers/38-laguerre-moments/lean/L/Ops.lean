module
public import L.Trim
@[expose] public section
namespace Lag.Pack
open Finset

def sumWord (x y : ℕ) := x+y-pad bias
def diffWord (x y : ℕ) := x+pad bias-y
def prodWord (x y : ℕ) := x*y+pad bias*pad bias + pad big - pad bias*(x+y)

structure Code (l : ℕ → Prop) (w : ℕ) (f : Family) : Prop where
  word : w = chart bias f
  support : Supported l f
  size : mass f < limit

theorem size_pad {f : Family} (hf : mass f < limit) : mass f < bias :=
  hf.trans (by decide)

theorem sub_word {x y z : ℕ} (h : (x:ℤ)-y=z) : x-y=z := by omega

variable {l : ℕ → Prop} {u v : ℕ} {f g : Family}

theorem Code.weight (h : Code l u f) : weight bias u = mass f := by
  rw [h.word,weight_eq (K:=bias) ⟨70,rfl⟩ bias_room (size_pad h.size)]

theorem code_of_small (he : u = chart bias f) (hs : Supported l f)
    (hm : mass f < bias) (hw : weight bias u < limit) : Code l u f := by
  rw [he,weight_eq (K:=bias) ⟨70,rfl⟩ bias_room hm] at hw
  exact ⟨he,hs,hw⟩

namespace Code
variable (a : Code l u f) (b : Code l v g)
include a b
theorem add (hw : Pack.weight bias (sumWord u v) < limit) :
    Code l (sumWord u v) (f+g) := by
  have h := (mass_add f g).trans_lt ((Nat.add_lt_add a.size b.size).trans
    (show limit+limit < bias by decide))
  refine code_of_small ?_ ?_ h hw
  · rw [sumWord,a.word,b.word]
    apply sub_word
    rw [Nat.cast_add,chart_cast (size_pad a.size),chart_cast (size_pad b.size),chart_cast h,bill_add]
    ring
  intro i hi hne
  by_contra hn
  exact hne (by rw [Pi.add_apply,not_not.mp (mt (a.support i hi) hn),
    not_not.mp (mt (b.support i hi) hn),add_zero])

theorem sub (hw : Pack.weight bias (diffWord u v) < limit) :
    Code l (diffWord u v) (f-g) := by
  have h := (mass_sub f g).trans_lt ((Nat.add_lt_add a.size b.size).trans
    (show limit+limit < bias by decide))
  refine code_of_small ?_ ?_ h hw
  · rw [diffWord,a.word,b.word]
    apply sub_word
    rw [Nat.cast_add,chart_cast (size_pad a.size),chart_cast (size_pad b.size),chart_cast h,bill_sub]
    ring
  intro i hi hne
  by_contra hn
  exact hne (by rw [Pi.sub_apply,not_not.mp (mt (a.support i hi) hn),
    not_not.mp (mt (b.support i hi) hn),sub_zero])

theorem prod_size : mass (mixed f g) ≤ limit^2 := by
  rw [sq]
  exact (mass_mul f g).trans (Nat.mul_le_mul a.size.le b.size.le)

variable {s : ℕ → ℝ} (hs : Chart l s)
include hs

theorem prod : prodWord u v = chart big (mixed f g) := by
  rw [prodWord,a.word,b.word]
  apply sub_word
  simp only [Nat.cast_add,Nat.cast_mul,chart_cast (size_pad a.size),chart_cast (size_pad b.size),
    chart_cast ((prod_size a b).trans_lt square_room),bill_mul (gold_chart hs.idx) a.support b.support]
  ring

variable [DecidablePred l]

theorem mul (hw : Pack.weight bias (compress l (prodWord u v)) < limit) :
    Code l (compress l (prodWord u v)) (trim l (mixed f g)) := by
  refine code_of_small ?_ (trim_support _ _) (trim_mass _ (prod_size a b)) hw
  rw [prod a b hs,compress_eq l ((prod_size a b).trans_lt square_room)]

theorem lost : waste l (prodWord u v) = mass (mixed f g-retain l (mixed f g)) := by
  rw [prod a b hs,waste_eq l ((prod_size a b).trans_lt square_room)]

end Code
end Lag.Pack
