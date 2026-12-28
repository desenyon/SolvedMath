module
public import N.Frame

@[expose] public section
noncomputable section
namespace Binary
open Set Module Finset
open scoped Classical

variable {d r n : ℕ} {B : Set (Space d)} {L : Frame B r n}
  {U : Set (Space d)} {a b : Space r} {C : Finset (Fin n)}
  {o : Space d → ℕ}

structure Star (L : Frame B r n) (a b : Space r) (C : Finset (Fin n)) (U : Set (Space d)) : Prop where
  ha : a ≠ 0
  hb : b ≠ 0
  val : ∀ x ∈ U, L.a x = a ∧ L.b x = b ∧ ∃ i ∈ C, mask (L.h x) = C.erase i
  sep : ∀ x ∈ U, ∀ z ∈ U, mask (L.h x) = mask (L.h z) → x = z

theorem level_start (L : Frame B r n) (u : ∀ x y, level L x < level L y → o x < o y) :
    ∀ x ∈ B, ∀ y ∈ (geom (Space d)).E \ B, o x < o y := by
  intro x hx y hy
  apply u
  have s : (mask (L.h y)).card ≤ n := by simpa using card_le_univ (mask (L.h y))
  simp only [level,ite_eq_left hx,ite_eq_right hy.2]
  split <;> omega

theorem Star.level_eq (s : Star L a b C U) {x} (u : x ∈ U) :
    level L x = n+1-(C.card-1) := by
  obtain ⟨l,r,i,t,w⟩ := s.val x u
  have e : ¬(L.a x = 0 ∨ L.b x = 0) := by simp [l,r,s.ha,s.hb]
  have g : x ∉ B := fun h => e (L.unit x h).1
  rw [level,ite_eq_right g,ite_eq_right e,w,card_erase_of_mem t]

theorem bit (v : Space n) (i : Fin n) : i ∈ mask v ↔ v i = 1 := by simp [mask]

theorem Star.avoids (s : Star L a b C U)
    (u : ∀ x y, level L x < level L y → o x < o y) :
    Avoids (geom (Space d)) o U := by
  intro D hd x hx m h

  obtain ⟨f,e,i,j,ij,fi,fj⟩ := circuit_sum hd hx
  have v (k : (D \ {x} : Set (Space d))) := s.val k.val (h k.property)
  choose w hw g using fun k : (D \ {x} : Set (Space d)) => (v k).2.2
  have inj : Function.Injective w := by
    intro k z t
    apply Subtype.ext
    exact s.sep _ (h k.property) _ (h z.property) (by rw [g,g,t])
  let q := ∑ k, f k
  have A : L.a x = q • a := by
    conv_lhs => rw [← e]
    rw [map_sum,Finset.sum_smul]
    refine Finset.sum_congr ?_ ?_
    · ext; simp
    intro k _
    rw [map_smul,(v k).1]
  have P (t : Fin n) : L.h x t = ∑ k : (D \ {x} : Set (Space d)), f k * L.h k.val t := by
    conv_lhs => rw [← e]
    rw [map_sum,Finset.sum_apply]
    simp
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext; simp
  have W (k : (D \ {x} : Set (Space d))) (p : f k = 1) : L.h x (w k) = q - 1 := by
    rw [P]
    calc
      _ = ∑ z : (D \ {x} : Set (Space d)), (f z - if z = k then f z else 0) := by
        refine Finset.sum_congr rfl ?_
        intro z _
        by_cases y : z = k
        · subst z
          have r : w k ∉ mask (L.h k.val) := by rw [g];simp
          have t := (two_values _).resolve_right (mt (bit _ _).mpr r)
          simp [t]
        have r : w k ∈ mask (L.h z.val) := by
          rw [g]
          exact mem_erase.mpr ⟨fun b => y (inj b.symm),hw k⟩
        simp [y,(bit _ _).mp r]
      _ = _ := by rw [sum_sub_distrib,sum_ite_eq',ite_eq_left (Finset.mem_univ _),p]
  have low := m i.val i.property.1
  suffices z : level L i.val < level L x from (u _ _ z).not_ge low
  rw [s.level_eq (h i.property)]
  rcases two_values q with z|z
  · have one (k : (D \ {x} : Set (Space d))) (p : f k = 1) : w k ∈ mask (L.h x) := by
      rw [bit,W k p,z]
      decide
    have r : x ∉ B := fun t =>
      ij (inj (card_le_one.mp (L.unit x t).2 _ (one i fi) _ (one j fj)))
    rw [level,ite_eq_right r,ite_eq_left (Or.inl (by rw [A,z,zero_smul]))]
    omega
  have H : mask (L.h x) ⊆ C := by
    intro t ht
    by_contra r
    have R (k : (D \ {x} : Set (Space d))) : L.h k.val t = 0 := by
      apply (two_values _).resolve_right
      intro f
      have p := (bit _ _).mpr f
      rw [g] at p
      exact r (mem_erase.mp p).2
    rw [bit,P] at ht
    simp [R] at ht
  have miss (k : (D \ {x} : Set (Space d))) (p : f k = 1) : w k ∉ mask (L.h x) := by simp [bit,W k p,z]
  have X : mask (L.h x) ⊂ C.erase (w i) := by
    refine ⟨fun t ht => mem_erase.mpr ⟨fun a => miss i fi (a ▸ ht),H ht⟩,?_⟩
    exact fun r => miss j fj (r (mem_erase.mpr ⟨fun a => ij (inj a.symm),hw j⟩))
  have c := Finset.card_lt_card X
  rw [card_erase_of_mem (hw i)] at c
  have f' : C.card ≤ n := by simpa using card_le_univ C
  have R : L.b x = q • b := by
    conv_lhs => rw [← e]
    rw [map_sum,Finset.sum_smul]
    refine Finset.sum_congr ?_ ?_
    · ext; simp
    intro k _
    rw [map_smul,(v k).2.1]
  have l : ¬(L.a x = 0 ∨ L.b x = 0) := by simp [A,R,z,s.ha,s.hb]
  rw [level,ite_eq_right (show x ∉ B from fun t => l (L.unit x t).1),ite_eq_right l]
  omega
