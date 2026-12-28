module
public import J.Grid

@[expose] public section
noncomputable section
namespace Web
open Finset Real

def chord (p r k : ℕ) := 1 - cos (2*π*((r:ℝ)+1+k)/p)
def polygon (p q r : ℕ) := (p:ℝ)/2 * ∑ k ∈ range q, log (chord p r k)

variable {p n r : ℕ}

theorem value {x : ℝ} (hz : x ∈ zone) :
    0 < 1-cos (2*(π*x)+π) ∧ log (1-cos (2*(π*x)+π)) = f x := by
  have hh : 0 < cos (π*x) := cos_pos_of_mem_Ioo (inside hz)
  rw [cos_add_pi,cos_two_mul,show 1 - -(2*cos (π*x)^2-1)=2*cos (π*x)^2 by ring]
  exact ⟨by positivity, by rw [log_mul (by norm_num) (by positivity),log_pow,f]; norm_num⟩

theorem arc {b : ℝ} (hp : p = n+1+2*r+1) (hb : 2*(p:ℝ)*b = n) (hm : b < 1/2)
    {k : ℕ} (hk : k ∈ range (n+1)) :
    0 < chord p r k ∧ log (chord p r k) = f (grid p b k) := by
  have ht : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  obtain ⟨hl,hu⟩ := span_grid ht hb (Nat.le_of_lt_succ (mem_range.mp hk))
  have hz : grid p b k ∈ zone := ⟨by linarith,by linarith⟩
  have eq : (p:ℝ) = n+1+2*(r:ℝ)+1 := by exact_mod_cast hp
  have e : 2*π*((r:ℝ)+1+k)/p = 2*(π*grid p b k)+π := by
    unfold grid
    field_simp
    linarith only [hb,eq]
  unfold chord
  rw [e]
  exact value hz

theorem arc_sum {b : ℝ} (hp : p = n+1+2*r+1) (hb : 2*(p:ℝ)*b = n) (hm : b < 1/2) :
    polygon p (n+1) r = (p:ℝ)/2 * samples p b n := by
  unfold polygon samples
  congr 1
  exact sum_congr rfl fun k hk => (arc hp hb hm hk).2

theorem poly_upper {q : ℕ} (hp : p = q+2*r+1) (hq : 2 ≤ q) :
    polygon p q r < c*q*((r:ℝ)+1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hn : 0 < n := by omega
  have h : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  let b : ℝ := n/(2*(p:ℝ))
  have he : 2*(p:ℝ)*b = n := by unfold b; field_simp
  have hp' : (p:ℝ) = n+1+2*(r:ℝ)+1 := by exact_mod_cast hp
  have hm : b < 1/2 := by unfold b; rw [div_lt_iff₀ (by positivity)]; linarith [(Nat.cast_nonneg (α:=ℝ) r)]
  rw [arc_sum hp he hm,Nat.cast_succ]
  refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left
    (grid_upper h hn (by unfold b; positivity) hm he) (by positivity)) ?_
  have h1 : (p:ℝ)/2*(1-2*b) = r+1 := by linarith
  rw [← h1]
  ring
