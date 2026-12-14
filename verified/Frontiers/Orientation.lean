import Frontiers.Balance
import Frontiers.Pivots

/-! Eulerian orientations and Pauling's entropy. Each Boolean choice on
an edge selects its first endpoint (true) or second endpoint (false)
as tail. The switch at the second endpoint makes true mean outgoing. -/
noncomputable section
namespace Ice
open Finset Stars Four Real
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Host V E)

def degree (v : V) := (G.inc univ v).card
def outgoing (x : E → Bool) (v : V) := ones (G.inc univ v) (shift (endFlip G v) x)
def orientations := (univ : Finset (E → Bool)).filter
  (fun x => ∀ i ∈ (univ : Finset V), 2 * outgoing G x i = degree G i)
def EO := (orientations G).card
def evenDegrees := ∀ i, degree G i % 2 = 0
def D (v : V) := (degree G v : ℝ)
def prob (d : ℕ) : ℝ := (d.choose (d/2) : ℝ) / 2^d
def probability := (EO G : ℝ) / (2:ℝ)^Fintype.card E
def rho := Real.log (EO G) / Fintype.card V
def estimate := (∑ i, Real.log ((degree G i).choose (degree G i/2) /
  (2:ℝ)^(degree G i/2))) / Fintype.card V

omit [DecidableEq E] [Fintype V] in
theorem tail_count (x : E → Bool) (v : V) : outgoing G x v =
    (univ.filter (fun e => (if x e then G.a e else G.b e) = v)).card := by
  unfold outgoing ones Host.inc
  rw [filter_filter]
  congr 1;apply filter_congr;intro e _
  have h := G.loopless e
  by_cases a : v = G.a e
  · subst v; cases p : x e <;> simp [endFlip,shift,h,h.symm,p]
  by_cases b : v = G.b e
  · subst v; cases p : x e <;> simp [endFlip,shift,h,h.symm,p]
  cases p : x e <;> simp [endFlip,shift,a,b,Ne.symm a,Ne.symm b]

lemma probability_eq :
    probability G = av (fun x => ∏ i, bal (G.inc univ i) (shift (endFlip G i) x)) := by
  let P (x : E → Bool) := ∀ i ∈ (univ : Finset V), 2 * outgoing G x i = degree G i
  have eq (x) : (∏ i, bal (G.inc univ i) (shift (endFlip G i) x)) = if P x then 1 else 0 := by
    unfold bal; rw [prod_boole];split <;> split <;> first | rfl | contradiction
  simp_rw [eq]
  rw [av,sum_boole, Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  unfold probability EO orientations
  congr 2

omit [DecidableEq E] in
lemma prob_pos (d : ℕ) : 0 < prob d := by
  have h := Nat.choose_pos (Nat.div_le_self d 2)
  unfold prob;positivity

/-- The lower bound counts all edge orientations satisfying actual balance. -/
theorem pauling_lower (he : evenDegrees G) : (∏ v, prob (degree G v)) ≤ probability G := by
  rw [probability_eq]
  have a := constant_bound G (fun i => bal (G.inc univ i)) (fun _ => outside_bal _)
    (fun _ => odd_bal _) (fun _ => signs _)
  exact le_trans (le_of_eq (prod_congr rfl (fun i _ => (bal_av _ (he i)).symm))) a

theorem positive (he : evenDegrees G) : 0 < probability G :=
  lt_of_lt_of_le (prod_pos fun _ _ => prob_pos _) (pauling_lower G he)

theorem exists_orientation (he : evenDegrees G) : ∃ x, ∀ v, 2 * outgoing G x v = degree G v := by
  have h := positive G he
  have e : 0 < EO G := by
    by_contra! z
    simp [probability,Nat.eq_zero_of_le_zero z] at h
  obtain ⟨x,hx⟩ := card_pos.mp e
  exact ⟨x,fun i => (mem_filter.mp hx).2 i (mem_univ _)⟩

lemma entropy_identity (he : evenDegrees G) :
    rho G - estimate G =
      (Real.log (probability G) - ∑ v, Real.log (prob (degree G v))) / Fintype.card V := by
  have pos := positive G he
  have ep : (EO G : ℝ) ≠ 0 := by
    intro h
    simp [probability,h] at pos
  have cn (d : ℕ) : (d.choose (d/2) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.div_le_self d 2)).ne'
  have hand : ∑ v, degree G v / 2 = Fintype.card E := by
    have a := Four.hand G univ
    rw [card_univ] at a
    have h : 2 * (∑ v, degree G v / 2) = ∑ v, (G.inc univ v).card := by
      rw [mul_sum]
      apply sum_congr rfl;intro i _
      change 2*(degree G i/2) = degree G i
      have := he i;omega
    omega
  have h (d : ℕ) (hd : d % 2 = 0) :
      log ((d.choose (d/2) : ℝ) / 2^(d/2)) =
        log (prob d) + (d/2 : ℕ) * log (2:ℝ) := by
    rw [prob,log_div (cn d) (by positivity),log_div (cn d) (by positivity),log_pow,log_pow]
    have u : (d:ℝ) = 2*((d/2 : ℕ) : ℝ) := by exact_mod_cast (show d = 2*(d/2) by omega)
    rw [u];ring
  unfold rho estimate
  rw [← sub_div,sum_congr rfl (fun v _ => h _ (he v)),sum_add_distrib,← sum_mul,← Nat.cast_sum,hand,
    probability,log_div ep (by positivity),log_pow]
  ring

theorem entropy_lower (he : evenDegrees G) : estimate G ≤ rho G := by
  apply sub_nonneg.mp
  rw [entropy_identity G he]
  apply div_nonneg _ (by positivity)
  have z := log_le_log (prod_pos fun i _ => prob_pos (degree G i)) (pauling_lower G he)
  rw [Real.log_prod _ _ (fun _ _ => (prob_pos _).ne')] at z
  exact sub_nonneg.mpr z
end Ice
