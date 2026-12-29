module
public import P.SelectCond

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data Function Finset Equiv
open scoped Classical
variable {n m k : ℕ} {J F : Type} [Field F] [Fintype F] [Fintype J] [Nonempty J]
  {ι : J → Fin n} {w : Fin n → ℝ} {x H l u t p : ℝ} {b : Dist (Fin n)}
  {d : Fin n → Dist (Cell F)}

theorem pick_three {ι : J → Fin (n+3)} (inj : Injective ι) (odd : (2:F) ≠ 0)
    (L : Laws F (n+3) m) {a : ℝ}
    (h : ∀ e : Perm (Fin (n+3)), pr (entries (smaller e L)) Bad ≤ a) :
    16/size J^4*avg (entries L) (fun X => triples (selected ι X)) ≤
      16/size J*a+48/size J^2 := by
  have pos := (pr_nonneg _ _).trans (h 1)
  have y (i j k : J) : pr (entries L) (fun A => selected ι A i j k) ≤
      ind (i=j) + ind (i=k) + ind (j=k) + a := by
    have u := pr_le (entries L) (fun A => selected ι A i j k)
    by_cases r : i=j
    · rw [yes r];linarith [ind_nonneg (i=k),ind_nonneg (j=k)]
    by_cases s : i=k
    · rw [yes s];linarith [ind_nonneg (i=j),ind_nonneg (j=k)]
    by_cases t : j=k
    · rw [yes t];linarith [ind_nonneg (i=j),ind_nonneg (i=k)]
    rw [no r,no s,no t,zero_add,zero_add,zero_add]
    obtain ⟨e,x,y,z⟩ := triple_perm (inj.ne r) (inj.ne s) (inj.ne t)
    refine le_trans ?_ (h e)
    rw [pr,pr,← smaller_avg]
    apply avg_le
    intro X
    unfold selected
    rw [← x,← y,← z]
    exact ind_mono (extra_delete odd X e)
  have q (i : J) : ∑ j, ind (i=j) = 1 := by simp [ind]
  have r : avg (entries L) (fun X => triples (selected ι X)) ≤
      3*size J^2+size J^3*a := by
    simp only [triples,avg_sum]
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => y i j k) ?_
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,q,size]
    exact le_of_eq (by ring)
  have jp := size_pos J
  apply (mul_le_mul_of_nonneg_left r (show 0 ≤ 16/size J^4 by positivity)).trans
  exact le_of_eq (by field_simp;ring)

theorem select_step (a : Pool ι w l x H) (pace : Pace l x (k+1) (size J))
    (matchWt : ∀ i, total w * b.wt i = w i)
    (h : ∀ i, Good p (w i) (d i)) (q : l = rate p)
    (e : m+1+k=n) (tail : exp (1/x-l*total w) ≤ u)
    (concentration : exp (-((1/x)^2/8)*(k+1:ℝ)) ≤ t) :
    pr (entries (bareLaw d (m+1))) Bad ≤
      fuseFrac l x (k+1) * off (size J) (cpAvg d m (focus ι)) +
      fog x*cpAvg d m b + (birth l x (k+1)-16/size J)*pr (entries (bareLaw d m)) Bad + u +
      16/(size J)^4*avg (entries (bareLaw d m)) (fun X => triples (selected ι X)) + t := by
  have v : ∀ i, DecayLaw l (w i) (forget (d i)) := by rw [q];exact fun i => (h i).decay
  have y := avg_le (entries (bareLaw d m)) fun W =>
    select_cond a pace matchWt _ v W (by omega : m+(k+1)=n) tail concentration
  simp only [avg_add,avg_mul,avg_off,avg_const] at y
  rw [pr,split_entries]
  exact y
