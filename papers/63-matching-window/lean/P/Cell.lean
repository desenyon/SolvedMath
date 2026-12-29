module
public import P.Decay

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {p w z : ℝ}

abbrev Cell (F : Type) := F × Bool

def forget (u : Dist (Cell F)) : Dist F := push u Prod.fst
def combine (r : Cell F × Cell F) : Cell F := (r.1.1-r.2.1,r.1.2 || r.2.2)
def couple (u v : Dist (Cell F)) := push (both u v) combine

theorem forget_couple (u v : Dist (Cell F)) :
    forget (couple u v) = diff (forget u) (forget v) := by
  apply dist_ext
  intro f
  let g (x : V F 1) := f (x 0)
  have j (a : Dist F) (h : V F 1 → ℝ) :
      avg (joint (fun _ => a)) h = avg a (fun x => h (add x 0)) := by
    rw [split_avg]
    have t (s : V F 0) : s=0 := Subsingleton.elim _ _
    refine Eq.trans ?_ (avg_const (joint (fun _ : Fin 0 => a)) _)
    exact avg_eq _ fun s => by rw [t s]
  have d := avg_diff (fun _ => forget u) (fun _ => forget v) g
  simp only [j,g,Pi.sub_apply,add_zero] at d
  rw [← d,avg_comm]
  simp only [forget,couple,push_avg,both_avg,combine]

def flag (x : F) : Cell F := (x,decide (x≠0))
def seed (F : Type) [Field F] [Fintype F] (h : 0 ≤ p) (u : p ≤ 1) :=
  push (coin F p h u) flag

def rate (p : ℝ) := p*(1-p)
def gap (p : ℝ) := -log (1-p)
def blank (p w : ℝ) := exp (-(gap p*w))

structure Good (p w : ℝ) (u : Dist (Cell F)) : Prop where
  original : w = 1 → ∀ (h : 0 ≤ p) (v : p ≤ 1), u = seed F h v
  low : 1 ≤ w
  tag : w = 1 ∨ 2 ≤ w
  decay : DecayLaw (rate p) w (forget u)
  cap : ∀ D : Data, 0 < D.temp → D.temp ≤ p → CeilLaw (D.edge w) (forget u)
  loose : ∀ x, u.wt x ≠ 0 → x.2=false → x.1=0
  none : pr u (fun x => x.2=false) = blank p w
  single : w = 1 → ∀ x, u.wt x ≠ 0 → x.2=true → x.1≠0

theorem blank_add (p x y : ℝ) : blank p (x+y) = blank p x * blank p y := by
  rw [blank,blank,blank,← exp_add];congr 1;ring

theorem pair_none (u v : Dist (Cell F)) :
    pr (couple u v) (fun x => x.2=false) =
      pr u (fun x => x.2=false) * pr v (fun x => x.2=false) := by
  unfold pr couple
  rw [push_avg,both_avg]
  have e (x y : Cell F) : ind ((combine (x,y)).2=false) =
      ind (x.2=false) * ind (y.2=false) := by
    rcases x with ⟨i,_|_⟩ <;> rcases y with ⟨j,_|_⟩ <;> simp [combine,ind]
  simp only [e,avg_mul,avg_rmul]

theorem edge_pair {D : Data} {x y : ℝ} (r : 0 < D.temp) (a : 1 ≤ x) {p q : Dist F}
    (h : CeilLaw (D.edge y) p) (g : CeilLaw (D.edge x) q) :
    CeilLaw (D.edge (y+x)) (diff p q) := by
  intro z
  have e : ∑ i, p.wt (z+i) = 1 := (Equiv.sum_comp (Equiv.addLeft z) p.wt).trans p.total
  have t : 0 ≤ D.edge x := by
    rw [Data.edge]
    have : 0 ≤ x := by linarith
    exact div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
      (by norm_num)
  have b := bounded_average q g t (Data.edge_le D x)
    (fun i => p.wt (z+i)) (fun i => h _) e (fun i => p.pos _)
  apply le_trans b
  have j : exp (-(2*D.temp*(y+x))) = exp (-(2*D.temp*x))*exp (-(2*D.temp*y)) := by
    rw [← exp_add]
    congr 1
    ring
  unfold Data.edge
  rw [j]
  exact le_of_eq (by ring)

theorem Good.merge {u v : Dist (Cell F)} (a : Good p w u) (b : Good p z v) :
    Good p (w+z) (couple u v) := by
  refine ⟨fun g => by linarith [a.low,b.low],by linarith [a.low,b.low],Or.inr (by linarith [a.low,b.low]),?_,?_,?_,?_,?_⟩
  · rw [forget_couple]
    exact diff_decay a.decay b.decay
  · intro D r t
    rw [forget_couple]
    exact edge_pair r b.low (a.cap D r t) (b.cap D r t)
  · intro x h g
    by_contra ne
    apply h
    change avg (both u v) (fun t => ind (combine t=x)) = 0
    unfold avg
    apply sum_eq_zero
    rintro ⟨i,j⟩ _
    change u.wt i * v.wt j * ind (combine (i,j)=x) = 0
    by_cases eq : combine (i,j)=x
    · subst x
      simp [combine] at g
      by_cases h₁ : u.wt i = 0
      · simp [h₁]
      by_cases h₂ : v.wt j = 0
      · simp [h₂]
      exact (ne (by simp [combine,a.loose i h₁ g.1,b.loose j h₂ g.2])).elim
    rw [no eq,mul_zero]
  · rw [pair_none,a.none,b.none,blank_add]
  · intro t; linarith [a.low,b.low]
