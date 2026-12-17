import Transfer

/-! Exact endpoint for increasing the coefficient. The laws are
allowed to depend on the coefficient and on the family. -/
open Finset
namespace Frankl.Joint
noncomputable section
open scoped Classical
variable {V X Y : Type} [DecidableEq V] [Fintype X] [Fintype Y]
    {r : X → Finset V} {s : Y → Finset V} {x : V}
    {w : X → ℝ} {p q : V → ℝ} {k : ℝ}

theorem freq_cap (h : Mass r w) (y : V) : freq r w y ≤ size w := by
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  exact h.pos _

theorem cap (h : Mass r w) (l : Law s p) :
    mean (ground s) p (freq r w) ≤ size w := by
  refine le_trans (b := ∑ a ∈ ground s, p a * size w) ?_ ?_
  · exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (freq_cap h a) (l.pos _)
  rw [← sum_mul,l.norm,one_mul]

theorem start (a : Rows r w) (o : Table (rightRows r x))
    (l : Common (leftRows r x) p) (c : Common (rightRows r x) q) :
    Meets r x 3 p q w := by
  unfold Meets rightRows
  rw [trace_ground (erase_subset _ _)]
  norm_num
  exact a.two_laws o c l

theorem Transfer.all (a : Table r) (o : Table (rightRows r x))
    (l : Common (leftRows r x) p) (t : Transfer r (rightRows r x))
    (hk : 3 ≤ k) : Possible r x k := by
  obtain ⟨q,c,g⟩ := t
  refine ⟨p,q,l,c,?_⟩
  intro u m
  have f := g u m
  rw [freq_mean r u c.toLaw] at f
  have d := start ⟨a,m⟩ o l c
  unfold Meets at d ⊢
  linarith only [d,mul_nonneg (sub_nonneg.mpr hk) f]

theorem Block.limit (o : Table (rightRows r x))
    (d : Block r (rightRows r x)) :
    ∃ K : ℝ, ∀ k : ℝ, 3 ≤ k → Possible r x k → k ≤ K := by
  obtain ⟨u,h,ε,he,g⟩ := d.uniform o
  refine ⟨1+2*size u/ε,?_⟩
  rintro k hk ⟨a,b,l,c,win⟩
  have m := win u h
  unfold Meets at m
  have v := mul_le_mul_of_nonneg_left (g b c) (show 0 ≤ k-1 by linarith only [hk])
  rw [add_comm (1:ℝ),← sub_le_iff_le_add,le_div_iff₀ he]
  linarith only [v,m,cap h l.toLaw,freq_cap h x,variation_nonneg r u x]

theorem endpoint (a : Table r) (o : Table (rightRows r x))
    (l : Common (leftRows r x) p) :
    Transfer r (rightRows r x) ↔ ∀ K : ℝ, ∃ k : ℝ, K < k ∧ Possible r x k := by
  constructor
  · intro t K
    exact ⟨max 3 K + 1,(le_max_right _ _).trans_lt (lt_add_one _),
      t.all a o l ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))⟩
  intro g
  by_contra no
  obtain ⟨K,h⟩ := Block.limit o ((block_iff r o).mp no)
  obtain ⟨k,e,m⟩ := g (max 3 K)
  exact ((le_max_right _ _).trans_lt e).not_ge (h k ((le_max_left _ _).trans e.le) m)

theorem Possible.bound (a : Table r) (hx : x ∈ ground r) (m : Mass r w)
    (hk : 3 ≤ k) (g : Possible r x k) :
    ∃ y ∈ ground r, k * size w + variation r w x ≤ (2*k+1)*freq r w y := by
  obtain ⟨y,hy,h⟩ := exists_max_image _ (freq r w) a.has_ground
  obtain ⟨l,c,t,z,f⟩ := g
  have bnd {S : Finset V} {p : V → ℝ} (s : S ⊆ ground r) (p0 : ∀ i, 0 ≤ p i)
      (n : ∑ i ∈ S, p i = 1) : mean S p (freq r w) ≤ freq r w y := by
    have e := sum_le_sum (s := S) fun i hi => mul_le_mul_of_nonneg_left (h i (s hi)) (p0 i)
    rw [← sum_mul,n,one_mul] at e
    exact e
  have v := bnd ((lower_ground r x).trans (erase_subset _ _)) t.pos t.norm
  have u : ground (rightRows r x) ⊆ ground r := by
    rw [rightRows,trace_ground (erase_subset _ _)]
    exact erase_subset _ _
  have e := mul_le_mul_of_nonneg_left (bnd u z.pos z.norm)
    (show 0 ≤ 2*k-2 by linarith only [hk])
  have d := f w m
  unfold Meets leftRows at d
  exact ⟨y,hy,by linarith only [v,e,d,h x hx]⟩
end
end Frankl.Joint
