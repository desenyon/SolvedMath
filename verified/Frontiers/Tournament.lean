import Frontiers.Pauling
import Stars.Isomorphism
import Frontiers.Transfer
/-! The regular-tournament comparison, keeping its external input explicit. -/
noncomputable section
namespace Ice
open Stars Real Finset

abbrev Pairs (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
def complete (n : ℕ) : Host (Fin n) (Pairs n) where
  a e := e.val.1
  b e := e.val.2
  loopless e := ne_of_lt e.property
  simple e f h := by
    have a := Set.ext_iff.mp h e.val.1
    have b := Set.ext_iff.mp h e.val.2
    simp at a b
    have x := e.property
    have y := f.property
    apply Subtype.ext;apply Prod.ext <;> omega

lemma complete_degree (d : ℕ) (i : Fin (d+1)) : degree (complete (d+1)) i = d := by
  have b : (complete (d+1)).nb univ i = univ.erase i := by
    ext j;rw [Host.adjacent,mem_erase]
    constructor
    · rintro ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ⟨((complete _).loopless e).symm,mem_univ _⟩
      exact ⟨(complete _).loopless e,mem_univ _⟩
    intro h
    rcases lt_or_gt_of_ne h.1 with a|a
    · exact ⟨⟨(j,i),a⟩,Or.inr ⟨rfl,rfl⟩⟩
    exact ⟨⟨(i,j),a⟩,Or.inl ⟨rfl,rfl⟩⟩
  rw [degree,← Four.deg,b,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.add_sub_cancel]

def RT (n : ℕ) := EO (complete n)
lemma eo_pos {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Host V E) (he : evenDegrees G) : 0 < (EO G:ℝ) := by
  obtain ⟨x,h⟩ := exists_orientation G he
  exact_mod_cast (show 0 < EO G from card_pos.mpr ⟨x,mem_filter.mpr
    ⟨mem_univ _,fun v _ => h v⟩⟩)

def baseline (d : ℕ) := log ((d.choose (d/2):ℝ) / 2^(d/2))
/-- The lower side of the cited uniform logarithmic estimate in Section 7. -/
def TournamentInput (A : ℝ) :=
  ∀ d : ℕ, 0 < d → d % 2 = 0 →
    baseline d + (log d - A)/d ≤ log (RT (d+1)) / ((d:ℝ)+1)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Host V E)

theorem comparison [Nonempty V] (he : evenDegrees G) (hd : ∀ v, 0 < degree G v)
    {A : ℝ} (input : TournamentInput A) :
    (EO G : ℝ) ≤ exp ((binaryConstant+1/2+A) * ∑ v, 1 / D G v) *
      ∏ v, (RT (degree G v+1):ℝ) ^ (1/(D G v+1)) := by
  have rt (v : V) : 0 < (RT (degree G v+1):ℝ) := by
    apply eo_pos;intro i;rw [complete_degree];exact he v
  have u := (pauling G he hd).2.1
  rw [rho,estimate,← sub_div,div_le_div_iff_of_pos_right (by positivity),
    sub_le_iff_le_add] at u
  rw [← log_le_log_iff (eo_pos G he) (mul_pos (exp_pos _)
    (prod_pos fun i _ => Real.rpow_pos_of_pos (rt i) _)),
    log_mul (exp_pos _).ne' (prod_pos fun i _ => Real.rpow_pos_of_pos (rt i) _).ne',
    log_exp,Real.log_prod _ _ (fun i _ => (Real.rpow_pos_of_pos (rt i) _).ne'),
    mul_sum,← sum_add_distrib]
  apply u.trans
  rw [← sum_add_distrib]
  apply sum_le_sum;intro i _
  rw [log_rpow (rt i)]
  have b := input _ (hd i) (he i)
  unfold loss D
  unfold baseline at b
  simp only [div_eq_mul_inv] at b ⊢
  linarith only [b]
end Ice
