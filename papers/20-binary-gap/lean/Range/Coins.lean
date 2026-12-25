module
public import Range.Bounds
@[expose] public section
namespace BinaryRange
open Finset

def Coins (h : ℕ) (b z : ℤ) : Prop :=
  ∃ d : ℕ → ℤ, (∀ j, 0 ≤ d j ∧ d j ≤ b) ∧ (∑ j ∈ range (h+1), d j*E h j) = z

theorem coin {h i : ℕ} (hi : i≤h) {d : ℤ} (hd : 0≤d) : Coins h d (d*E h i) := by
  refine ⟨fun j => if i=j then d else 0,fun j => by dsimp; split <;> omega,?_⟩
  simp [ite_mul, hi]

theorem Coins.add {h : ℕ} {b c z w : ℤ} (a : Coins h b z) (a' : Coins h c w) :
    Coins h (b+c) (z+w) := by
  obtain ⟨d,hd,rfl⟩ := a
  obtain ⟨d',hd',rfl⟩ := a'
  exact ⟨fun j => d j + d' j,fun j => ⟨add_nonneg (hd j).1 (hd' j).1,
    add_le_add (hd j).2 (hd' j).2⟩,by simp [add_mul,sum_add_distrib]⟩

theorem E_bounds (h j : ℕ) (hh : h%2=0) (hn : 3≤h) (hj : 2*j≤h) :
    0 ≤ E h j ∧ E h j ≤ ((h:ℤ)+1)*fac h := by
  suffices 0 ≤ E h j ∧ E h j ≤ ((j:ℤ)+1)*fac h by
    exact ⟨this.1,this.2.trans (mul_le_mul_of_nonneg_right (by omega) (fac_pos h).le)⟩
  induction j with
  | zero =>
    obtain ⟨ha,hb,_⟩ := E_zero h hn
    simpa using And.intro ha.le hb
  | succ j ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨hw,hw',_⟩ := W_bounds h j hh (by omega)
    have e : fac (h-(2*j+1)) ≤ fac h := by
      unfold fac
      exact_mod_cast Nat.factorial_le (by omega : h-(2*j+1) ≤ h)
    rw [E_step h j (by omega)]
    push_cast
    constructor <;> linarith

def budget (h : ℕ) : ℤ := 32*((h:ℤ)+1)^2

theorem shift_bound (h j : ℕ) (hh : h%2=0) (hj : 2*j+2≤h) :
    fac (h+1-2*j) ≤ budget h * W h j := by
  let a := h-(2*j+1)
  obtain ⟨hw,_,hlo⟩ := W_bounds h j hh hj
  rw [show h+1-2*j=a+2 by unfold a;omega,fac_step (a+2) (by omega),
    show a+2-1=a+1 by omega,fac_step (a+1) (by omega),Nat.add_sub_cancel,← mul_assoc]
  have ha : ((a+2:ℕ):ℤ) * ((a+1:ℕ):ℤ) ≤ ((h:ℤ)+1)^2 := by
    rw [sq]
    unfold a
    exact mul_le_mul (by omega) (by omega) (by omega) (by omega)
  calc
    _ ≤ ((h:ℤ)+1)^2 * (32*W h j) := mul_le_mul ha hlo (fac_pos a).le (sq_nonneg _)
    _ = _ := by unfold budget;ring

theorem cover (h j t : ℕ) (hh : h%2=0) (hn : 3≤h) (hj : 2*(j+t)=h) :
    ∃ T : ℤ, 0≤T ∧ T≤t*(budget h * (((h:ℤ)+1)*fac h)) ∧
      ∀ z : ℤ, 0≤z → z < fac (h+1-2*j) → Coins h (t*budget h) (T+z) := by
  induction t generalizing j with
  | zero =>
    refine ⟨0,by omega,by simp,?_⟩
    intro z hz he
    rw [show h+1-2*j=1 by omega,show fac 1=1 by rfl] at he
    rw [show z=0 by omega]
    exact ⟨fun _ => 0,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨T,hT,hb,g⟩ := ih (j+1) (by omega)
    obtain ⟨ha,hc⟩ := E_bounds h j hh hn (by omega)
    have hp : 0≤budget h := by unfold budget;positivity
    refine ⟨T+budget h*E h j,add_nonneg hT (mul_nonneg hp ha),?_,?_⟩
    · push_cast
      rw [add_mul,one_mul]
      exact add_le_add hb (mul_le_mul_of_nonneg_left hc hp)
    intro z hz he
    obtain ⟨hw,hu,_⟩ := W_bounds h j hh (by omega)
    let d := z/W h j
    have hd : 0≤d := Int.ediv_nonneg hz hw.le
    have hd' : d<budget h := Int.ediv_lt_of_lt_mul hw (he.trans_le (shift_bound h j hh (by omega)))
    have r := g (z%W h j) (Int.emod_nonneg _ hw.ne') (by
      rw [show h+1-2*(j+1)=h-(2*j+1) by omega]
      exact (Int.emod_lt_of_pos z hw).trans_le hu)
    have A := coin (h:=h) (i:=j) (by omega) (show 0≤budget h-d by omega)
    have C := coin (h:=h) (i:=j+1) (by omega) hd
    have D := r.add (A.add C)
    rw [E_step h j (by omega),sub_add_cancel,show
      T+z%W h j+((budget h-d)*E h j+d*(E h j+W h j))=T+budget h*E h j+z by
        unfold d; linarith [Int.mul_ediv_add_emod z (W h j)]] at D
    simpa [add_mul] using D

end BinaryRange
