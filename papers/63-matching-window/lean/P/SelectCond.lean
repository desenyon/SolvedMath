module
public import P.SelectRate

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data Function Finset
open scoped Classical

variable {n m k : ℕ} {J F : Type} [Field F] [Fintype F] [Fintype J] [Nonempty J]
  {ι : J → Fin n} {w : Fin n → ℝ} {x H l u t : ℝ} {b : Dist (Fin n)}

def selected (ι : J → Fin n) (X : Arr F n m) (i j k : J) :=
  Expo.extra X (ι i) (ι j) (ι k)

theorem select_cond (a : Pool ι w l x H) (pace : Pace l x (k+1) (size J))
    (matchWt : ∀ i, total w * b.wt i = w i)
    (p : Fin n → Dist F) (h : ∀ i, DecayLaw l (w i) (p i)) (X : Arr F n m)
    (d : m+(k+1)=n) (tail : exp (1/x-l*total w) ≤ u)
    (concentration : exp (-((1/x)^2/8)*(k+1:ℝ)) ≤ t) :
    pr (joint p) (fun y => Bad (add y X)) ≤
      fuseFrac l x (k+1) * off (size J) (coll (focus ι) (feat X)) +
      fog x*coll b (feat X) +
      (birth l x (k+1)-16/size J)*ind (Bad X) + u +
      16/(size J)^4*triples (selected ι X) + t := by
  have np := size_pos J
  have big : 0 < 1-1/size J := by rw [sub_pos,div_lt_iff₀ np];linarith [pace.hp]
  have tp := (exp_pos _).le.trans concentration
  by_cases v : Bad X
  · have e : triples (selected ι X) = size J^3 := by
      have q (i j k) : selected ι X i j k := ⟨ι i,by simp only [bad_feat v]⟩
      simp [triples,q,size];ring
    rw [bad_coll v,bad_coll v,yes v,e,off,div_self big.ne',
      show 16/size J^4 * size J^3 = 16/size J by field_simp]
    linarith only [Pace.equality l x (k+1),pr_le (joint p) (fun y => Bad (add y X)),tp,
      (exp_pos _).le.trans tail]
  obtain ⟨S,j,hj⟩ := pivot_sep v d
  have sizeS : (S.card:ℝ) = (k+1:ℝ) := by simp [j]
  have y := a.probe matchWt p h (feat X) 0 S
  simp only [lin_out,out_bad] at y
  have xp : 0 < x := by linarith [a.xp]
  have g := selected_mean ι (feat X) (selected ι X) (fun _ _ _ j eq => ⟨ι j,eq⟩)
    S hj (one_div_pos.mpr xp) (by rw [div_le_iff₀ xp];linarith [a.xp]) a.lp
  rw [sizeS] at g
  have lo := coll_floor (feat X ∘ ι)
  have e := sub_nonneg.mpr lo
  have z := g.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right
    pace.range.2.2 e) le_rfl) concentration)
  have nn : 0 ≤ triples (selected ι X) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
  have f := pace.bound.1
  have q : 0 ≤ 1-fog x := by linarith [pace.bound.2.1]
  have c : coll (flat J) (feat X ∘ ι)-1/size J ≤ off (size J) (coll (flat J) (feat X ∘ ι)) := by
    rw [off,le_div_iff₀ big]
    exact mul_le_of_le_one_right e (sub_le_self _ (one_div_pos.mpr np).le)
  rw [no v,mul_zero,_root_.add_zero,focus_coll]
  apply le_trans _ (add_le_add_left (add_le_add_left (add_le_add_left
    (add_le_add_left (mul_le_mul_of_nonneg_left c pace.offers.1) _) _) _) _)
  have m1 := mul_le_mul_of_nonneg_left z q
  have m2 := mul_nonneg f (show 0 ≤ 16/size J^4*triples (selected ι X)+t by positivity)
  unfold fuseFrac fog
  unfold fog at m1 m2
  linarith only [m1,m2,tail,y]
