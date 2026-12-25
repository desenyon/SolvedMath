module
public import Range.Digits
@[expose] public section
namespace SignRange
open Finset
variable {k b : ℕ}
abbrev Word (k b : ℕ) := Fin b → Digit k

def stream (f : Word k b) (i : ℕ) : Digit k :=
  if hi : i<b then f ⟨i,hi⟩ else fun _ => false

def encode (f : Word k b) (j : ℕ) : Digit k :=
  if j%2=0 then stream f (j/2) else fun i => !(stream f (j/2) i)

theorem paired (h L : ℕ) (f : Word k b) (t : ℕ) (ht : 4*t≤L) :
    (∑ j ∈ range (2*t), bin (encode f j)*entry L h j) = -terms h L (stream f) t := by
  induction t with
  | zero => simp [terms]
  | succ t ih =>
    have e0 : encode f (2*t)=stream f t := by
      rw [encode,ite_eq_left (by omega : 2*t%2=0),show 2*t/2=t by omega]
    have e1 : encode f (2*t+1)=(fun i => !(stream f t i)) := by
      rw [encode,ite_eq_right (by omega : (2*t+1)%2≠0),show (2*t+1)/2=t by omega]
    have e : entry L h (2*t)-entry L h (2*t+1)= -weight L h (2*t) :=
      adjacent L h (2*t) (by omega)
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih (by omega),e0,e1,bin_not,
      terms,terms,sum_range_succ]
    rw [show entry L h (2*t) = -weight L h (2*t)+entry L h (2*t+1) by omega]
    ring

theorem score_inj {h L : ℕ} (hh : 10*L+20≤h) (hk : 4*2^k+2≤h) (hb : 4*b≤L) :
    Function.Injective (fun f : Word k b => score h L (encode f)) := by
  intro f g e
  have he (i : ℕ) : encode f (2*b+i)=encode g (2*b+i) := by
    have h0 : ¬ (2*b+i)/2 < b := by omega
    simp [encode,stream,h0]
  have eq : terms h L (stream f) b=terms h L (stream g) b := by
    let r := L+1-2*b
    have add : L+1=2*b+r := by unfold r; omega
    change score _ _ _ = score _ _ _ at e
    unfold score at e
    rw [add,sum_range_add,sum_range_add,paired h L f b hb,paired h L g b hb] at e
    simp_rw [he] at e
    exact neg_inj.mp (add_right_cancel e)
  rcases separated hh hk (stream f) (stream g) b hb with hes|⟨hp,hes⟩
  · funext i
    simpa [stream,i.isLt] using hes i.val i.isLt
  · rw [eq,sub_self,abs_zero,mul_zero] at hes
    exact ((weight_pos hh (j:=2*(b-1)) (by omega)).not_ge hes).elim

end SignRange
