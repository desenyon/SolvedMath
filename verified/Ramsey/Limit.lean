import Ramsey.Scaling
import Ramsey.Clebsch
/-! An extremal ratio, convergence and the lower bound 16/7. -/
noncomputable section
namespace DoubleStar
open Filter Topology Finset

theorem down {t a b n m : ℕ} (h : Bad t a b n) (hm : m ≤ n) : Bad t a b m := by
  classical
  obtain ⟨U,w,G,rfl,h⟩ := h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card U by simpa using hm)
  let H : Coloring (Fin m) (Fin t) := ⟨fun i j => G.col (f i) (f j),fun i j => G.symm _ _⟩
  refine ⟨_,inferInstance,H,Fintype.card_fin _,?_⟩
  rintro ⟨c,x,y,S,T,ne,hc,rfl,rfl,d,p,q⟩
  apply h
  refine ⟨c,f x,f y,S.map f,T.map f, f.injective.ne ne,hc,card_map _,card_map _,
    (disjoint_map f).mpr d,?_,?_⟩
  · intro z hz; obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    obtain ⟨i,j,k⟩ := p u hu; exact ⟨f.injective.ne i,f.injective.ne j,k⟩
  · intro z hz; obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    obtain ⟨i,j,k⟩ := q u hu; exact ⟨f.injective.ne i,f.injective.ne j,k⟩

def maxBad (a : ℕ) := sSup {n : ℕ | Bad 3 a a n}
def R (a : ℕ) := maxBad a + 1

lemma order_le {a n : ℕ} (h : Bad 3 a a n) : n ≤ 3*a+2 := by
  classical
  obtain ⟨U,w,G,rfl,h⟩ := h
  exact order_bound ((criterion G a).mp h)
lemma bd (a : ℕ) : BddAbove {n : ℕ | Bad 3 a a n} := ⟨3*a+2,fun _ h => order_le h⟩
lemma at_max (a : ℕ) : Bad 3 a a (maxBad a) :=
  Nat.sSup_mem (s:={n : ℕ | Bad 3 a a n}) ⟨_,balanced a⟩ (bd a)

theorem ramsey {a n : ℕ} : Bad 3 a a n ↔ n < R a := by
  rw [R,Nat.lt_succ_iff]
  exact ⟨fun h => le_csSup (bd a) h,fun h => down (at_max a) h⟩

def ratios : Set ℝ := {z | ∃ a n : ℕ, Bad 3 a a n ∧ z = n / ((a:ℝ)+1)}
def L : ℝ := sSup ratios
lemma avail : ratios.Nonempty := ⟨_,0,_,balanced 0,rfl⟩
lemma cap : ∀ z ∈ ratios, z ≤ 3 := by
  rintro _ ⟨a,n,h,rfl⟩
  rw [div_le_iff₀ (by positivity : 0 < (a:ℝ)+1)]
  have p : (n:ℝ) ≤ 3*a+2 := by exact_mod_cast order_le h
  linarith
lemma ratio_le {a n : ℕ} (h : Bad 3 a a n) : n / ((a:ℝ)+1) ≤ L :=
  le_csSup (show BddAbove ratios from ⟨3,cap⟩) ⟨a,n,h,rfl⟩
lemma upperL : L ≤ 3 := csSup_le avail cap

lemma transfer {a n A : ℕ} (h : Bad 3 a a n) (hA : a+1 ≤ A) :
    n / ((a:ℝ)+1) - (n:ℝ)/A ≤ (R A : ℝ)/A := by
  let r := A/(a+1)
  have hr : 1 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hA)
  have hp : (a+1)*r ≤ A+1 := by
    rw [Nat.mul_comm]; exact (Nat.div_mul_le_self ..).trans (by omega)
  have scale := ramsey.mp (scaling h r A hr hp)
  have pa : (A:ℝ) ≤ (a+1:ℝ)*(r+1:ℝ) := by
    have eq := Nat.div_add_mod A (a+1)
    have rem := Nat.mod_lt A (show 0 < a+1 by omega)
    exact_mod_cast (show A ≤ (a+1)*(r+1) by rw [Nat.mul_add,Nat.mul_one];unfold r;omega)
  have pn : (n:ℝ)*r < R A := by exact_mod_cast scale
  have ha : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A by omega)
  rw [sub_le_iff_le_add, ← add_div,div_le_div_iff₀ (by positivity) ha]
  nlinarith [mul_le_mul_of_nonneg_left pa (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right pn.le (show (0:ℝ) ≤ a+1 by positivity)]

theorem converges : Tendsto (fun a : ℕ => (R a:ℝ)/a) atTop (𝓝 L) := by
  have hz (c : ℝ) : Tendsto (fun a : ℕ => c/a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [tendsto_order];constructor
  · intro u hu
    obtain ⟨_,⟨a,n,h,rfl⟩,e⟩ := exists_lt_of_lt_csSup avail hu
    have q : Tendsto (fun A : ℕ => n/((a:ℝ)+1)-(n:ℝ)/A) atTop (𝓝 (n/((a:ℝ)+1))) := by
      simpa using (tendsto_const_nhds (x:=(n:ℝ)/(a+1))).sub (hz n)
    filter_upwards [q.eventually_const_lt e,eventually_ge_atTop (a+1)] with A b k
    exact lt_of_lt_of_le b (transfer h k)
  · intro u hu
    have q : Tendsto (fun a : ℕ => L+(L+1)/a) atTop (𝓝 L) := by
      simpa using (tendsto_const_nhds (x:=L)).add (hz (L+1))
    filter_upwards [q.eventually_lt_const hu,eventually_gt_atTop 0] with a b k
    have p := (div_le_iff₀ (by positivity : 0 < (a:ℝ)+1)).mp (ratio_le (at_max a))
    apply lt_of_le_of_lt _ b
    have k' : 0 < (a:ℝ) := by exact_mod_cast k
    rw [div_le_iff₀ k',add_mul,div_mul_cancel₀ _ k'.ne', R,Nat.cast_add,Nat.cast_one]
    linarith

theorem lowerL : (16:ℝ)/7 ≤ L := by
  by_contra! e
  obtain ⟨m,hm⟩ := exists_nat_gt (16/(16-7*L))
  have pos : 0 < 16-7*L := by linarith
  have q := (div_lt_iff₀ pos).mp hm
  have b := ratio_le (balanced (7*m))
  rw [div_le_iff₀ (by positivity)] at b
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 7)] at b
  push_cast at b
  linarith [upperL]

theorem supremum : L = sSup (Set.range fun a : ℕ => ((R a:ℝ)-1)/(a+1)) := by
  let f : ℕ → ℝ := fun a => ((R a:ℝ)-1)/(a+1)
  have eq (a : ℕ) : f a = (maxBad a:ℝ)/(a+1) := by simp [f,R]
  have h (a : ℕ) : f a ≤ L := by rw [eq]; exact ratio_le (at_max a)
  have bd : BddAbove (Set.range f) := ⟨L,by rintro _ ⟨a,rfl⟩; exact h a⟩
  apply le_antisymm
  · apply csSup_le avail
    rintro _ ⟨a,n,p,rfl⟩
    apply le_trans _ (le_csSup bd (Set.mem_range_self a))
    rw [eq]
    have ne : n ≤ maxBad a := Nat.le_of_lt_succ (ramsey.mp p)
    exact div_le_div_of_nonneg_right (by exact_mod_cast ne) (by positivity)
  · exact csSup_le (Set.range_nonempty f) (by rintro _ ⟨a,rfl⟩; exact h a)

theorem gap (δ : ℝ) (hd : δ < 2/7) :
    ∀ᶠ a : ℕ in atTop, (2+δ)*a < (R a:ℝ) := by
  have b : 2+δ < L := by linarith [lowerL]
  filter_upwards [converges.eventually_const_lt b,eventually_gt_atTop 0] with a h ha
  exact (lt_div_iff₀ (by exact_mod_cast ha : 0 < (a:ℝ))).mp h
end DoubleStar
