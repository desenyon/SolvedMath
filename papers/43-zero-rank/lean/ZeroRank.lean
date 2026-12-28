module
public import Z.Slots
public import Z.Normalize
@[expose] public section
noncomputable section
namespace Vanish
open Matrix

def Guarantees (a R : ℕ) : Prop :=
  ∀ q n r : ℕ, Odd q → 3 ≤ q → n+1=2^a*q → R ≤ r → r ≤ n → Possible n r

theorem realize {a q n r : ℕ} (ho : Odd q) (hq : 3 ≤ q)
    (hn : n+1=2^a*q) (hr : 2^a<r) (h : r≤n) : Possible n r := by
  obtain ⟨k,rfl⟩ := ho
  have e : n+1=2^a*(3+2*(k-1)) := by
    rw [hn,show 3+2*(k-1) = 2*k+1 by omega]
  exact achieve a rfl e hr h

theorem one_gap (a d n r : ℕ) (hn : n+1+2^a=2^(a+d+2)) :
    Possible n r ↔ 2^a < r ∧ r ≤ n := by
  have hm : 0 < (2:ℕ)^a := by positivity
  have he : n+1 = 2^a*(2^(d+2)-1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add,← add_assoc,← hn]
    omega
  have hd : 4 ≤ (2:ℕ)^(d+2) := by
    rw [pow_add]
    have : 0 < (2:ℕ)^d := by positivity
    norm_num; omega
  have hg : 3 * 2^a ≤ n+1 := by
    rw [he,mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  constructor
  · intro h
    exact (necessary (by omega) (admissible_power (k:=a+d+2) (m:=2^a)
      (by omega) (Or.inr ⟨a,rfl⟩)) h).2
  · rintro ⟨h1,h2⟩
    refine realize ?_ (by omega) he h1 h2
    exact ⟨2^(d+1)-1,by rw [pow_succ] at hd ⊢; omega⟩

theorem threshold (a R : ℕ) : Guarantees a R ↔ 2^a<R := by
  constructor
  · intro h
    by_contra! he
    let n := 2^a*3-1
    have hp : 0 < (2:ℕ)^a := by positivity
    have e : n+1=2^a*3 := by unfold n; omega
    have hg : n+1+2^a=2^(a+0+2) := by rw [e,pow_add,add_zero]; ring
    exact (lt_irrefl _) ((one_gap a 0 n (2^a) hg).mp
      (h 3 n (2^a) (by decide) le_rfl e he (by omega))).1
  · exact fun h _ _ _ ho hq hn hr => realize ho hq hn (lt_of_lt_of_le h hr)

theorem nonsingular (n : ℕ) (hn : 0<n) :
    (∃ A : Mat (Fin n), Sign A ∧ A.permanent=0 ∧ A.det ≠ 0) ↔
      ¬∃ a : ℕ, n+1=2^a := by
  constructor
  · rintro ⟨A,hs,hp,_⟩ ⟨a,ha⟩
    have h : Possible n A.rank := ⟨A,hs,hp,rfl⟩
    exact (necessary hn (admissible_power (m:=0) (k:=a) (by omega) (Or.inl rfl)) h).1 rfl
  · intro h
    obtain ⟨a,q,ho,e⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero n)
    change n+1=2^a*q at e
    have hq : 3≤q := by
      obtain ⟨k,hk⟩ := ho
      by_contra! hl
      exact h ⟨a,by rw [e,show q=1 by omega,mul_one]⟩
    have ht := Nat.mul_le_mul_left (2^a) hq
    rw [← e] at ht
    have hp : 0 < (2:ℕ)^a := by positivity
    obtain ⟨A,hs,hp,hr⟩ := realize ho hq e (r:=n) (by omega) le_rfl
    refine ⟨A,hs,hp,?_⟩
    rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit,
      mulVec_surjective_iff_rank_eq_card,Fintype.card_fin,hr]
