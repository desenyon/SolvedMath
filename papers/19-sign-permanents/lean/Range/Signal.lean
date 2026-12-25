module
public import Range.Block
@[expose] public section
noncomputable section
namespace SignRange
open Finset
variable {J R : Type*} [Fintype J] [DecidableEq J] [CommRing R]
variable {x : J → R} {z : R} {d n m : ℕ} {f g : J → ℤ}

def Signal (x : J → R) (z : R) (d n : ℕ) (f : J → ℤ) :=
  ∃ a b : R, Makes (Allowed x univ z) (d+n) a ∧ Makes (Allowed x univ z) (d+n) b ∧
    ∀ i, (a-b)*x i=(f i:R)*(∏ j, x j)*z^n

omit [DecidableEq J] in
theorem quiet (x : J → R) (z : R) (d n : ℕ) :
    Signal x z d n (fun _ => 0) := by
  have h : Allowed x univ z (z+signedSum x univ (fun _ => true)) := ⟨_,rfl⟩
  have e := (Makes.one h).pow (d+n)
  rw [Nat.mul_one] at e
  exact ⟨_,_,e,e,by simp⟩

omit [DecidableEq J] in
theorem joinSignal (hx : ∀ i, x i*x i=0)
    (ha : Signal x z d n f) (hc : Signal x z d m g) :
    Signal x z d (n+(d+m)) (fun i => f i + g i) := by
  obtain ⟨a,b,aa,ab,e⟩ := ha
  obtain ⟨c,t,ac,at',q⟩ := hc
  unfold Signal
  rw [← Nat.add_assoc d n]
  refine ⟨_,_,aa.mul ac,ab.mul at',?_⟩
  intro i
  let v := ∏ j, x j
  have ha := ab.absorb (allow_absorb hx univ z)
  have hc := ac.absorb (allow_absorb hx univ z)
  calc
    _ = (a-b)*x i*c + (c-t)*x i*b := by ring
    _ = (f i:R)*z^n*(v*c)+(g i:R)*z^m*(v*b) := by rw [e,q]; unfold v; ring
    _ = _ := by rw [ha,hc,Int.cast_add]; simp only [pow_add]; ring

omit [DecidableEq J] in
theorem repeatSignal (hx : ∀ i, x i*x i=0)
    (ha : Signal x z d n f) (hc : Signal x z d m g) (r : ℕ) :
    Signal x z d (n+r*(d+m)) (fun i => f i + (r:ℤ)*g i) := by
  induction r with
  | zero => simpa using ha
  | succ r ih =>
    have h := joinSignal hx ih hc
    simpa only [Nat.succ_mul,Int.natCast_succ,add_mul,one_mul,add_assoc] using h

theorem unit_signal (hx : ∀ i, x i*x i=0) (hd : Fintype.card J = d+1)
    (hp : 0<d) (z : R) (i : J) :
    Signal x z d (2^d-d) (fun j => if j=i then factor d else 0) := by
  let s := (univ : Finset J).erase i
  have hs : #s=d := by simp [s,hd]
  have hi : i ∉ s := notMem_erase _ _
  have he : insert i s = univ := insert_erase (mem_univ i)
  have hq (a : R) (ha : Allowed x s z a) : Makes (Allowed x univ z) 2 (a*a) := by
    have hh (b : Bool) : Allowed x univ z (a+(sign b:R)*x i) := by
      rw [← he]
      apply allow_add hi z _ b
      obtain ⟨f,rfl⟩ := ha
      exact ⟨f,by ring⟩
    have e := (Makes.one (hh true)).mul (Makes.one (hh false))
    have h : (a+(sign true:R)*x i)*(a+(sign false:R)*x i) = a*a := by
      simp [sign]
      rw [← sub_eq_add_neg,show (a+x i)*(a-x i)=a*a-x i*x i by ring,hx,sub_zero]
    rwa [h] at e
  obtain ⟨a,b,ha,hb,_,e⟩ := block hx s (card_pos.mp (hs.symm ▸ hp)) z _ hq
  rw [hs] at ha hb e
  have hm : d+(2^d-d)=2^d := Nat.add_sub_of_le Nat.lt_two_pow_self.le
  refine ⟨a,b,by rwa [hm],by rwa [hm],?_⟩
  intro j
  rw [e]
  dsimp only
  by_cases h : j=i
  · subst j
    rw [ite_eq_left rfl]
    calc
      _ = (factor d:R)*((∏ t ∈ s, x t)*x i)*z^(2^d-d) := by ring
      _ = _ := by rw [show (∏ t ∈ s, x t)*x i=∏ t, x t from prod_erase_mul _ _ (mem_univ i)]
  · have hj : j ∈ s := mem_erase.mpr ⟨h,mem_univ j⟩
    rw [ite_eq_right h,mul_right_comm _ _ (x j),mul_assoc _ (∏ t ∈ s, x t) (x j),vanish hx hj]
    simp


theorem pack (hx : ∀ i, x i*x i=0) (hd : Fintype.card J=d+1) (hp : 0<d)
    (z : R) (w : J → ℕ) (s : Finset J) (a : ℕ) :
    Signal x z d (a+(∑ i ∈ s, w i)*2^d)
      (fun j => if j ∈ s then (w j:ℤ)*factor d else 0) := by
  induction s using Finset.induction_on with
  | empty => simpa using quiet x z d a
  | @insert i s hi ih =>
    have h := repeatSignal hx ih (unit_signal hx hd hp z i) (w i)
    rw [Nat.add_sub_of_le (Nat.lt_two_pow_self (n:=d)).le] at h
    rw [sum_insert hi,add_mul,add_comm (w i*2^d),← add_assoc]
    convert h using 1
    funext j
    by_cases e : j = i
    · subst j; simp [hi]
    · simp [e]

theorem create (hx : ∀ i, x i*x i=0) (hd : Fintype.card J=d+1) (hp : 0<d)
    (z : R) (w : J → ℕ) (h : (∑ i, w i)*2^d ≤ n) :
    Signal x z d n (fun i => (w i:ℤ)*factor d) := by
  simpa only [Nat.sub_add_cancel h,mem_univ,ite_true] using
    pack hx hd hp z w univ (n-(∑ i, w i)*2^d)

end SignRange
