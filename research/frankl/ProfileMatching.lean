import SliceMatching

/-! The same injection can preserve all the chosen coordinates at
once. Add their tight tests before applying Hall's theorem. Equality
of the sum along a containment forces equality term by term. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
open Twins
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x y : V} {q : V → ℝ}

def choices (r : X → Finset V) (w : X → ℝ) (x : V) :=
  (kept r x).filter (ChoiceAt r w x)

@[simp] theorem mem_choices : y ∈ choices r w x ↔ ChoiceAt r w x y :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.other,h⟩⟩

def profileMass (r : X → Finset V) (w : X → ℝ) (x : V) (i : Views r x) :=
  ∑ y ∈ choices r w x, upperSlice r w x y i

theorem Rows.profile_mass (b : Rows r w) (x : V) : Mass (P r x) (profileMass r w x) :=
  ⟨fun i => sum_nonneg (fun y _ => (b.slice_mass x y).pos i),
   fun _ _ e => sum_le_sum (fun y _ => (b.slice_mass x y).inc e)⟩

theorem Boundary.profile_tight (b : Boundary r w) (c : Common (P r x) q) :
    mean (ground (P r x)) q (score (P r x) (profileMass r w x)) = 0 := by
  rw [Twins.expand]
  simp only [profileMass,sum_mul]
  rw [sum_comm]
  refine sum_eq_zero ?_
  intro y hy
  rw [← Twins.expand]
  exact (b.tight_slice (mem_choices.mp hy) c).2

theorem Rows.profile_eq (b : Rows r w) {i j : Views r x} (s : j.val ⊆ i.val)
    (e : profileMass r w x j = profileMass r w x i) (h : ChoiceAt r w x y) :
    upperSlice r w x y j = upperSlice r w x y i := by
  have a (z : V) : upperSlice r w x z j ≤ upperSlice r w x z i :=
    (b.slice_mass x z).inc s
  refine (a y).eq_of_not_lt ?_
  intro bad
  exact e.not_lt (sum_lt_sum (fun z _ => a z) ⟨y,mem_choices.mpr h,bad⟩)

def profileSources (r : X → Finset V) (w : X → ℝ) (x : V) :=
  (choices r w x).biUnion (sliceSources r w x)

theorem Boundary.profile_matching (b : Boundary r w) (c : Common (P r x) q) :
    ∃ f : ↥(profileSources r w x) → Views r x, Function.Injective f ∧
      ∀ i, (f i).val ⊂ i.val.val ∧ upperAt r w x (f i) = upperAt r w x i.val ∧
        Light r w x q (f i) ∧ ∀ z, ChoiceAt r w x z → (z ∈ (f i).val ↔ z ∈ i.val.val) := by
  have p (i) (hi : i ∈ profileSources r w x) : 0 < profileMass r w x i := by
    obtain ⟨z,hz,g⟩ := mem_biUnion.mp hi
    exact sum_pos' (fun a _ => (b.rows.slice_mass x a).pos i)
      ⟨z,hz,(mem_filter.mp g).2.1⟩
  have a (i) (hi : i ∈ profileSources r w x) : load q i = 1 := by
    obtain ⟨z,hz,g⟩ := mem_biUnion.mp hi
    obtain ⟨u,o|k⟩ := (mem_filter.mp g).2
    · exact b.slice_full_load (mem_choices.mp hz) c o u
    rw [load,k,← ground_eq]
    exact c.norm
  obtain ⟨f,hf,k⟩ := match_load c (b.rows.profile_mass x) (b.profile_tight c) _ p a
  refine ⟨f,hf,?_⟩
  intro i
  obtain ⟨e,g,d⟩ := k i
  obtain ⟨y,hy,v⟩ := mem_biUnion.mp i.property
  have h := mem_choices.mp hy
  have pi := (mem_filter.mp v).2.1
  have z := b.rows.profile_eq e.1 g h
  have pf : 0 < upperSlice r w x y (f i) := z.symm ▸ pi
  have o : Original r x (f i) := by
    by_contra bad
    rw [b.slice_full_load h c bad pf] at d
    norm_num at d
  have yi : y ∈ i.val.val := by
    by_contra n
    simp [upperSlice,n] at pi
  have yj : y ∈ (f i).val := by
    by_contra n
    simp [upperSlice,n] at pf
  rw [upperSlice,ite_eq_left yj] at pf
  rw [upperSlice,ite_eq_left yj,upperSlice,ite_eq_left yi] at z
  have u := present pf
  have j : 0 < cheap r w x (f i) := by
    rw [b.rows.cheap_of_upper (f i) u]
    obtain ⟨m,hm⟩ := o
    rw [lowerAt,← hm,b.table.at_present]
    exact b.all_pos m
  refine ⟨e,z,⟨⟨o,u⟩,j,d⟩,?_⟩
  intro t ht
  refine ⟨fun l => e.1 l,?_⟩
  intro ti
  by_contra nt
  have iz := b.rows.profile_eq e.1 g ht
  rw [upperSlice,ite_eq_right nt,upperSlice,ite_eq_left ti,← z] at iz
  exact pf.ne iz


theorem Boundary.load_missing (b : Boundary r w) (h : ChoiceAt r w x y)
    (c : Common (P r x) q) {i : Views r x} (t : Twin r x i) (n : y ∉ i.val) :
    load q i = 0 := by
  obtain ⟨a,ha⟩ := t.2
  have p : 0 < upperAt r w x i := by
    rw [upperAt,← ha,b.table.at_present]
    exact b.all_pos a
  apply sum_eq_zero
  intro z hz
  exact le_antisymm (not_lt.mp fun d => b.missed h c (view_sub i hz) d t.1 n p hz) (c.pos _)

theorem Boundary.positive_choices (b : Boundary r w) (c : Common (P r x) q)
    {i : Views r x} (t : Twin r x i) (p : 0 < load q i) : choices r w x ⊆ i.val := by
  intro z hz
  by_contra n
  exact p.ne' (b.load_missing (mem_choices.mp hz) c t n)

/-- On a single positive level of a tight test the total tilt vanishes. -/
theorem Common.exact_level (c : Common r q) (m : Mass r w)
    (e : mean (ground r) q (score r w) = 0) {d : ℝ} (p : 0 < d) :
    ∑ i ∈ univ.filter (fun j => w j = d), value r q i = 0 := by
  by_cases h : d ∈ univ.image w
  · have a (v) (hv : v ∈ univ.image w) :
        ∑ i ∈ univ.filter (fun j => w j = v), w i * value r q i ≤ 0 := by
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      have l : (∑ i ∈ univ.filter (fun i => w i = w j), w i * value r q i) =
          w j * ∑ i ∈ univ.filter (fun i => w i = w j), value r q i := by
        rw [mul_sum]
        exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
      rw [l]
      rcases (m.pos j).eq_or_lt with z|k
      · rw [← z,zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos k.le
        (c.level_lower m e k univ (fun _ _ _ _ => mem_univ _))
    have t (i) (hi : i ∈ (univ : Finset X)) : w i ∈ univ.image w := mem_image_of_mem w hi
    rw [Twins.expand,← sum_fiberwise_of_maps_to t] at e
    have g := (sum_eq_zero_iff_of_nonpos a).mp e d h
    apply (mul_eq_zero.mp (show d * ∑ i ∈ univ.filter (fun i => w i = d),
      value r q i = 0 from ?_)).resolve_left p.ne'
    rw [mul_sum,← g]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  apply sum_eq_zero
  intro i hi
  exact (h (mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩)).elim

/-- Any union of inclusion components within positive levels is balanced. -/
theorem Common.closed_exact (c : Common r q) (m : Mass r w)
    (e : mean (ground r) q (score r w) = 0) (s : Finset X)
    (p : ∀ i ∈ s, 0 < w i)
    (l : ∀ i j, r i ⊆ r j → w i = w j → (i ∈ s ↔ j ∈ s)) :
    ∑ i ∈ s, value r q i = 0 := by
  have t (i) (hi : i ∈ s) : w i ∈ s.image w := mem_image_of_mem w hi
  rw [← sum_fiberwise_of_maps_to t]
  apply sum_eq_zero
  intro d hd
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
  let u := univ.filter fun i => w i = w a
  let v := s.filter fun i => w i = w a
  have g : v ⊆ u := fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have pv (i) (hi : i ∈ u) : 0 < w i := by
    rw [(mem_filter.mp hi).2]
    exact p a ha
  have z : ∑ i ∈ v, value r q i ≤ 0 := by
    apply c.lower_levels m e v (fun i hi => pv i (g hi))
    intro i j ij eq hj
    obtain ⟨hs,hj⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨(l i j ij eq).mpr hs,eq.trans hj⟩
  have b : ∑ i ∈ u \ v, value r q i ≤ 0 := by
    apply c.lower_levels m e _ (fun i hi => pv i (mem_sdiff.mp hi).1)
    intro i j ij eq hj
    obtain ⟨ju,jn⟩ := mem_sdiff.mp hj
    have f := (mem_filter.mp ju).2
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,eq.trans f⟩,?_⟩
    intro h
    exact jn (mem_filter.mpr ⟨(l i j ij eq).mp (mem_filter.mp h).1,f⟩)
  have d : ∑ i ∈ u, value r q i = 0 := c.exact_level m e (p a ha)
  rw [sum_sdiff_eq_sub g,d] at b
  exact le_antisymm z (sub_nonpos.mp b)

def profileCell (r : X → Finset V) (w : X → ℝ) (x : V) (A : Finset V) (d : ℝ) :=
  univ.filter fun i : Views r x =>
    ∀ y, ChoiceAt r w x y → upperSlice r w x y i = if y ∈ A then d else 0

theorem mem_profileCell {A : Finset V} {d : ℝ} {i : Views r x} (p : 0 < d)
    (a : A.Nonempty) (s : A ⊆ choices r w x) :
    i ∈ profileCell r w x A d ↔ upperAt r w x i = d ∧ (choices r w x ∩ i.val) = A := by
  constructor
  · intro hi
    have h := (mem_filter.mp hi).2
    obtain ⟨y,hy⟩ := a
    have f := h y (mem_choices.mp (s hy))
    rw [ite_eq_left hy,upperSlice] at f
    have u : upperAt r w x i = d := by
      split at f
      · exact f
      exact (p.ne f).elim
    refine ⟨u,?_⟩
    ext z
    by_cases hz : z ∈ choices r w x
    · have g := h z (mem_choices.mp hz)
      rw [upperSlice,u] at g
      by_cases v : z ∈ i.val <;> by_cases t : z ∈ A <;>
        simp [hz,v,t,p.ne,p.ne'] at g ⊢
    have n : z ∉ A := fun zA => hz (s zA)
    simp [hz,n]
  rintro ⟨h,g⟩
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro z hz
  simp [upperSlice,h,← g,mem_choices,hz]

/-- At every positive weight and every nonempty proper choice profile,
the numbers of paired and upper-only traces are equal. -/
theorem Boundary.profile_count (b : Boundary r w) {A : Finset V} {d : ℝ} (p : 0 < d)
    (a : A.Nonempty) (s : A ⊂ choices r w x) :
    ((profileCell r w x A d).filter (Original r x)).card =
      ((profileCell r w x A d).filter fun i => ¬Original r x i).card := by
  obtain ⟨y,hy⟩ := a
  have h := mem_choices.mp (s.1 hy)
  obtain ⟨q,c⟩ := (b.one_drop h.head).1
  obtain ⟨z,hz,nz⟩ := exists_of_ssubset s
  let u := profileCell r w x A d
  have uy (i) (hi : i ∈ u) : 0 < upperSlice r w x y i := by
    rw [(mem_filter.mp hi).2 y h,ite_eq_left hy]
    exact p
  have g : ∑ i ∈ u, value (P r x) q i = 0 := by
    apply c.closed_exact (b.rows.profile_mass x) (b.profile_tight c)
    · intro i hi
      exact sum_pos' (fun j _ => (b.rows.slice_mass x j).pos i) ⟨y,s.1 hy,uy i hi⟩
    intro i j ij e
    have f (t) (ht : ChoiceAt r w x t) := b.rows.profile_eq ij e ht
    constructor
    · intro hi
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro t ht
      rw [← f t ht]
      exact (mem_filter.mp hi).2 t ht
    intro hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro t ht
    rw [f t ht]
    exact (mem_filter.mp hj).2 t ht
  have eq : ∑ i ∈ u, value (P r x) q i =
      ((u.filter fun i => ¬Original r x i).card : ℝ) - (u.filter (Original r x)).card := by
    rw [← sum_boole,← sum_boole,← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [load_value c]
    by_cases o : Original r x i
    · obtain ⟨k,v⟩ := (mem_profileCell p ⟨y,hy⟩ s.1).mp hi
      have n : z ∉ i.val := fun zi => nz (v ▸ mem_inter.mpr ⟨hz,zi⟩)
      have l := b.load_missing (mem_choices.mp hz) c ⟨o,present (k.symm ▸ p)⟩ n
      simp [o,l]
    rw [b.slice_full_load h c o (uy i hi)]
    norm_num [o]
  rw [eq] at g
  exact Nat.cast_injective (R := ℝ) (sub_eq_zero.mp g).symm
end
end Frankl
