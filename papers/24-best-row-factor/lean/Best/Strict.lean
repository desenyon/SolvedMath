module
public import Best.Exchange

@[expose] public section
noncomputable section
namespace Best
open Equiv Real Finset
variable {k : ℕ} {a x : Fin k → ℝ} {c : ℝ}

def varied (a : Fin k → ℝ) := ∃ t s, a t ≠ a s

theorem split_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 < splitProb u v := div_pos hu (add_pos hu hv)

theorem split_lt {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    splitProb u v < 1 := (div_lt_one (add_pos hu hv)).mpr (lt_add_of_pos_right _ hv)

theorem split_log {u v : ℝ} (hu : 0 < u) (hv : 0 < v) {t w : ℝ}
    (he : splitProb u v = splitProb (exp t) (exp w)) : t-w = log u - log v := by
  unfold splitProb at he
  rw [div_eq_div_iff (add_pos hu hv).ne' (by positivity)] at he
  have hh : u * exp w = exp t * v := by linarith
  have h := congrArg log hh
  rw [log_mul hu.ne' (exp_pos _).ne', log_mul (exp_pos _).ne' hv.ne',log_exp,log_exp] at h
  linarith

theorem ratio_lt (hb : balanced a x c) (hk : 3 ≤ k) {t s : Fin k} (h : x s < x t) :
    x t - x s < 2 * (log (a t) - log (a s)) := by
  have hh := (U_pair x h.le).2.2 h (by simpa using hk)
  linarith [hb t,hb s]

theorem not_both (ha : ∀ t, 0 < a t) (hb : balanced a x c) (hk : 3 ≤ k)
    {t s : Fin k} (hd : a t ≠ a s) (u v : Fin k) :
    splitProb (a t * a u) (a s * a v) ≠ splitProb (exp (x t)) (exp (x s)) ∨
    splitProb (a t * a u) (a s * a v) ≠ splitProb (exp (x u)) (exp (x v)) := by
  by_contra! h
  have hs := @split_log (a t*a u) (a s*a v) (mul_pos (ha t) (ha u)) (mul_pos (ha s) (ha v))
  have h1 := hs h.1
  have h2 := hs h.2
  rw [log_mul (ha t).ne' (ha u).ne',log_mul (ha s).ne' (ha v).ne'] at h1 h2
  rcases lt_trichotomy (x s) (x t) with hlt|he|hgt
  · linarith [ratio_lt hb hk hlt,ratio_lt hb hk (show x v < x u by linarith)]
  · have h3 := (U_pair x he.le).1
    have h4 := (U_pair x he.ge).1
    exact hd (log_injOn_pos (ha t) (ha s) (by linarith [hb t,hb s]))
  · linarith [ratio_lt hb hk hgt,ratio_lt hb hk (show x u < x v by linarith)]

def charges (a x : Fin k → ℝ) :=
  let s := univ.image (fun ts : Fin k × Fin k => splitProb (exp (x ts.1)) (exp (x ts.2)))
  let t := univ.image (fun p : (Fin k × Fin k) × (Fin k × Fin k) =>
    splitProb (a p.1.1 * a p.2.1) (a p.1.2 * a p.2.2))
  (insert 1 t ×ˢ s).image (fun p => cost p.1 p.2)

def floorCost (a x : Fin k → ℝ) (δ : ℝ) :=
  0 < δ ∧ ∀ y ∈ charges a x, 0 < y → δ ≤ y

theorem floor_exists (a x : Fin k → ℝ) : ∃ δ, floorCost a x δ := by
  classical
  let s := insert (1:ℝ) ((charges a x).filter fun y => 0 < y)
  obtain ⟨d,h,hm⟩ := exists_min_image s id ⟨1,mem_insert_self _ _⟩
  refine ⟨d,?_,fun y hy hp => hm y (mem_insert_of_mem (mem_filter.mpr ⟨hy,hp⟩))⟩
  rcases mem_insert.mp h with rfl|h
  · norm_num
  · exact (mem_filter.mp h).2

theorem charge_single {δ : ℝ} (h : floorCost a x δ) (t s : Fin k) :
    δ ≤ cost 1 (splitProb (exp (x t)) (exp (x s))) := by
  apply h.2
  · exact mem_image.mpr ⟨(1,_),mem_product.mpr ⟨mem_insert_self _ _,
      mem_image.mpr ⟨(t,s),mem_univ _,rfl⟩⟩,rfl⟩
  · exact cost_pos one_pos (split_pos (exp_pos _) (exp_pos _))
      (split_lt (exp_pos _) (exp_pos _)).ne'

theorem charge_double {δ : ℝ} (h : floorCost a x δ) (ha : ∀ t, 0 < a t)
    (t s u v : Fin k) (hne : splitProb (a t*a u) (a s*a v) ≠ splitProb (exp (x t)) (exp (x s))) :
    δ ≤ cost (splitProb (a t*a u) (a s*a v)) (splitProb (exp (x t)) (exp (x s))) := by
  apply h.2
  · refine mem_image.mpr ⟨(splitProb (a t*a u) (a s*a v),splitProb (exp (x t)) (exp (x s))),
      mem_product.mpr ⟨mem_insert_of_mem ?_,mem_image.mpr ⟨(t,s),mem_univ _,rfl⟩⟩,rfl⟩
    exact mem_image.mpr ⟨((t,s),(u,v)),mem_univ _,rfl⟩
  · exact cost_pos (split_pos (mul_pos (ha _) (ha _)) (mul_pos (ha _) (ha _)))
      (split_pos (exp_pos _) (exp_pos _)) hne
end Best
