module
public import D.Inject

@[expose] public section
noncomputable section
namespace Dyadic
open Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {k b : ℕ}

def wt (x : V I) := #(univ.filter fun i => x i ≠ 0)

theorem wt_zero (I : Type) [Fintype I] : wt (0 : V I) = 0 := by simp [wt]

def Thin (k b : ℕ) (A : M I J) : Prop := ∃ c : V (Fin (k+1)), ∃ w, wt w ≤ b ∧ Hit c w A

theorem count_or {X : Type} [Fintype X] (P Q : X → Prop) :
    count (fun x => P x ∨ Q x) ≤ count P + count Q := by
  unfold count
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x
  simp

theorem count_sum {X Y : Type} [Fintype X] [Fintype Y] (P : Y → X → Prop) :
    count (fun x => ∃ y, P y x) ≤ ∑ y, count (P y) := by
  unfold count
  refine le_trans ?_ (card_biUnion_le (s:=univ) (t:=fun y => univ.filter (P y)))
  apply card_le_card
  intro x
  simp

variable [DecidableEq I] [DecidableEq J]

theorem volume (I : Type) [Fintype I] [DecidableEq I] (b : ℕ) :
    count (fun w : V I => wt w ≤ b) * 32^Fintype.card I ≤ 32^b * 33^Fintype.card I := by
  let f : I → F → ℕ := fun _ x => if x ≠ 0 then 1 else 32
  have h : ∑ x : F, (if x ≠ 0 then 1 else 32 : ℕ) = 33 := by decide
  have e : 33^Fintype.card I = ∑ w : V I, ∏ i, f i (w i) := by
    rw [← Fintype.prod_sum (κ:=fun _ : I => F) f]
    simp only [f,h,prod_const,card_univ]
  let S := univ.filter fun w : V I => wt w ≤ b
  rw [e,mul_sum]
  rw [show count (fun w : V I => wt w ≤ b) = #S by unfold count S; congr 1; ext; simp]
  rw [← smul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro w hw
  have hw' : wt w ≤ b := (mem_filter.mp hw).2
  have hh := card_filter_add_card_filter_not (s:=univ) (fun i => w i ≠ 0)
  unfold f
  rw [prod_ite,prod_const,prod_const,one_pow,Nat.one_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [card_univ] at hh
  unfold wt at hw'
  omega

theorem sparse_exp {N r : ℕ} (h : 32*b ≤ N)
    (hr : r * 32^N ≤ 32^b * 33^N) (hk : 2*(k+1) ≤ N) :
    2^b * 2^(k+1) * r * 2^k ≤ 2^N * 2^(k/2) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 16 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (32^N)^16)
  calc
    _ = (2^(b+(k+1)+k))^16 * (r * 32^N)^16 := by
      rw [pow_add,pow_add]
      ring
    _ ≤ (2^(b+(k+1)+k))^16 * (32^b * 33^N)^16 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)
    _ = (2^(b+(k+1)+k))^16 * ((32^b)^16 * (33^16)^N) := by rw [mul_pow,← pow_mul 33,← pow_mul 33, Nat.mul_comm N 16]
    _ ≤ (2^(b+(k+1)+k))^16 * ((32^b)^16 * (2^81)^N) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
    _ ≤ _ := by
      rw [mul_pow,show 32=2^5 by decide]
      repeat' rw [← pow_mul]
      repeat' rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      omega

theorem thin_bound (hb : 32*b ≤ Fintype.card I) (hk : 2*(k+1) ≤ Fintype.card I) :
    2^b * count (Thin k b : M I J → Prop) ≤ Fintype.card (M I J) := by
  let S := univ.filter fun w : V I => wt w ≤ b
  let U := V (Fin (k+1)) × ↥S
  let P (u : U) (A : M I J) := Hit u.1 u.2.val A
  have sub : count (Thin k b : M I J → Prop) ≤ ∑ u, count (P u) := by
    apply le_trans _ (count_sum P)
    apply count_le
    rintro A ⟨c,w,h,g⟩
    exact ⟨(c,⟨w,mem_filter.mpr ⟨mem_univ _,h⟩⟩),g⟩
  have su : Fintype.card U = 2^(k+1) * count (fun w : V I => wt w ≤ b) := by
    unfold U S count
    rw [Fintype.card_prod,sizeV,Fintype.card_fin,Fintype.card_coe]
    congr 2
    ext
    simp
  let d := 2^Fintype.card I * 2^(k/2)
  let T := Fintype.card (M I J)
  apply Nat.le_of_mul_le_mul_right _ (by unfold d; positivity : 0 < d)
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sub)).trans
  calc
    _ = 2^b * ∑ u, (count (P u) * 2^Fintype.card I * 2^(k/2)) := by
      unfold d
      rw [← sum_mul,← sum_mul]
      ring
    _ ≤ 2^b * ∑ _u : U, T * 2^k :=
      Nat.mul_le_mul_left _ (sum_le_sum fun u _ => hit_count u.1 u.2.val)
    _ = T * (2^b * 2^(k+1) * count (fun w : V I => wt w ≤ b) * 2^k) := by
      rw [sum_const,card_univ,su,smul_eq_mul]
      ring
    _ ≤ _ := Nat.mul_le_mul_left T (sparse_exp hb (volume I b) hk)
