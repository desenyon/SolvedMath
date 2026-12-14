import Frontiers.Upper
noncomputable section
namespace Four
open Stars Finset Ice
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def single (s : Finset E) (x : Signs E) := (5:ℝ)/8 * av (fun a => kernel2 s x (spin a))

lemma single_coeff (s t : Finset E) (h : t ⊆ s) :
    coeff (single s) t = (rawMoment t.card : ℝ)/16 := by
  unfold single coeff
  simp_rw [mul_assoc,← av_rmul,av_mul]
  rw [av_swap (fun x a => kernel2 s x (spin a) * chi t x)]
  have k (a : Label) := kernelCoeff _ _ h (spin a)
  unfold coeff at k
  simp_rw [k,oneMoment]
  ring

lemma single_out (s t : Finset E) (h : ¬ t ⊆ s) : coeff (single s) t = 0 := by
  obtain ⟨e,he,hn⟩ := not_subset.mp h
  apply outside _ _ he;intro x
  unfold single;congr 1;apply Stars.cong;intro a
  apply prod_congr rfl;intro i hi
  have z : i ≠ e := by rintro rfl;contradiction
  simp [Stars.flip,shift,z]

lemma single_rule (s t : Finset E) (d : s.card = 5) :
    |coeff (single s) t| = (-1:ℝ)^(t.card/2) * coeff (red s) t ∧
    (t.card%2 ≠ 0 → coeff (red s) t = 0) := by
  have f : red s = rad s (ok s.card) := rfl
  rw [f]
  by_cases h : t ⊆ s
  · have l := card_le_card h
    rw [radial _ _ _ h, single_coeff _ _ h,d]
    rw [d] at l
    generalize t.card = k at *
    interval_cases k <;> norm_num [transform,rawMoment,ok]
  simp [single_out s t h,rad_out s t _ h]

def W (G : Host V E) (x : V → Label) := ∏ e, K (x (G.a e)) (x (G.b e))

theorem single_sum (G : Host V E) :
    (av fun x => ∏ i, single (G.inc univ i) x) =
    ((5:ℝ)/8)^Fintype.card V * av (W G) := by
  let f (x : Signs E) (y : V → Label) := ∏ i, kernel2 (G.inc univ i) x (spin (y i))
  have a (x : Signs E) : (∏ i, single (G.inc univ i) x) =
      (5/8:ℝ)^Fintype.card V * av (f x) := by
    simp only [single,prod_mul_distrib,prod_const,card_univ]
    rw [← label_av (fun i j => kernel2 (G.inc univ i) x (spin j))]
  have e (y : V → Label) : (av fun x => f x y) = W G y := by
    let p (e : E) (b : Bool) := (1+sgn b*spin (y (G.a e)))*(1+sgn b*spin (y (G.b e)))
    have eq (x : Signs E) : f x y = ∏ i, p i (x i) := G.incidence univ
      (fun i e => 1 + sgn (x e) * spin (y i))
    simp_rw [eq,av_pi p];exact prod_congr rfl fun _ _ => edge_av _ _
  simp_rw [a,av_mul,av_swap f,e]

theorem five_lower (G : Host V E) (d : ∀ i, (G.inc univ i).card = 5)
    (bip : ∀ i, (∀ e ∈ G.inc univ i, i = G.b e) ∨ (∀ e ∈ G.inc univ i, i ≠ G.b e)) :
    (2:ℝ)^Fintype.card E * ((5/8:ℝ)^Fintype.card V * av (W G)) ≤ Palette.count Bool 3 G := by
  have h := switch_graph G (fun i => single (G.inc univ i)) (fun i => red (G.inc univ i))
    (fun _ _ n => rad_out _ _ (ok _) n)
    (fun i s => (single_rule _ s (d i)).2) (fun i s => (single_rule _ s (d i)).1)
  have p (x : Signs E) (i : V) : red (G.inc univ i) (shift (endFlip G i) x) =
      red (G.inc univ i) x := by
    let t := G.inc univ i
    rcases bip i with yes|no
    · have v : t.filter (fun e => shift (endFlip G i) x e = true) =
          t.filter (fun e => x e = false) := by
        apply filter_congr;intro e he
        cases m : x e <;> simp [shift,endFlip,yes e he,m]
      have a := Host.split_card t x
      change red t _ = red t _
      unfold red ones;rw [v]
      have k : t.card = 5 := d i
      unfold ok;split <;> split <;> first | rfl | omega
    · have v : t.filter (fun e => shift (endFlip G i) x e = true) =
          t.filter (fun e => x e = true) := by
        apply filter_congr;intro e he;simp [shift,endFlip,no e he]
      change red t _ = red t _
      unfold red ones;rw [v]
  simp_rw [p,single_sum G] at h
  rw [← G.count4_eq,← G.mass_univ4,Host.mass4,card_univ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact h.trans_eq (Stars.cong fun x => (G.factor4 univ x).symm)
end Four
