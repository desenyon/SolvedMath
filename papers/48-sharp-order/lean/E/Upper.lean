module
public import E.Closing

@[expose] public section
noncomputable section
namespace Expo
open Filter
variable {F : Type} [Field F] [Fintype F]

theorem uniform_upper (odd : (2:F) ≠ 0) :
    ∃ M : ℝ, 0<M ∧ ∀ n m : ℕ, m<n → Nbeta F n m ≤ M*m := by
  obtain ⟨c,hc,cu,h⟩ := scale_start odd
  obtain ⟨δ,s⟩ := some_weight F
  obtain ⟨N,t⟩ := eventually_atTop.1 (h.and (charge_le odd s))
  obtain ⟨r,M,K,L,l,g⟩ := make_bounds (size_three odd) hc cu s.1 (N+8)
  have H (a b : ℕ) (hb : b<a) : Nbeta F a b ≤ wall r M K b (a-b) := by
    induction a using Nat.strong_induction_on generalizing b with
    | h a ih =>
      have useIH (i j k : ℕ) (u : i<a) (v : j < i) (e : i-j=k) :
          Nbeta F i j ≤ wall r M K j k := e ▸ ih i u j v
      by_cases small : b ≤ L
      · exact (crude F a b hb.le).trans (g.wall_base _ _ small)
      by_cases one : a=b+1
      · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 3≤b by omega)
        subst a
        rw [show n+3+1-(n+3)=1 by omega]
        exact (t n (by omega)).1.trans (g.wall_start
          (useIH _ _ _ (by omega) (by omega) (by omega))
          (useIH _ _ _ (by omega) (by omega) (by omega))
          (useIH _ _ _ (by omega) (by omega) (by omega)))
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2≤b by omega)
      let d := a-(m+2)
      by_cases mid : d<K
      · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1≤a by omega)
        exact (scale_mid odd (n:=n) (m:=m) (d:=d+1) (by omega) (by omega)).trans
          (g.wall_mid mid (by omega)
            (useIH _ _ _ (by omega) (by omega) (by omega))
            (useIH _ _ _ (by omega) (by omega) (by omega))
            (useIH _ _ _ (by omega) (by omega) (by omega)) (Nbeta_nonneg _ _ _))
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 3≤a by omega)
      have bd : K≤d := by omega
      have hk := g.hk
      exact (scale_tail odd (n:=n) (m:=m) (d:=d) (by omega) (g.hk.trans bd) s
        (t (n+1) (by omega)).2).trans (g.wall_tail bd (by omega)
          (useIH _ _ _ (by omega) (by omega) (by omega))
          (useIH _ _ _ (by omega) (by omega) (by omega))
          (useIH _ _ _ (by omega) (by omega) (by omega))
          (useIH _ _ _ (by omega) (by omega) (by omega)) (Nbeta_nonneg _ _ _) (g.large _ bd))
  exact ⟨M,g.hm,fun n m h => (H n m h).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right g.hm.le (pow_le_one₀ g.hr.le g.ru)) (Nat.cast_nonneg _))⟩
