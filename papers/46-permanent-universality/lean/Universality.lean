module
public import E.Square

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Filter Topology
open scoped Classical
variable {F : Type} [Field F] [Fintype F]

theorem prime_full (h : Nat.Prime (Fintype.card F)) (K : Subfield F) : K = ⊤ := by
  have d : Nat.card K ∣ Nat.card F := K.toAddSubgroup.card_addSubgroup_dvd_card
  have t : 1 < Nat.card K := by rw [Nat.card_eq_fintype_card];exact Fintype.one_lt_card
  rw [← Nat.card_eq_fintype_card] at h
  have u := (Nat.bijective_iff_injective_and_card (fun x : K => (x : F))).mpr
    ⟨Subtype.val_injective,((h.dvd_iff_eq t.ne').mp d).symm⟩
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := u.2 x
  exact y.property

theorem iid_mix (p : Dist F) (h : ∃ u v, u ≠ v ∧ 0 < p.wt u ∧ 0 < p.wt v)
    (gen : Nat.Prime (Fintype.card F) ∨
      ∀ (K : Subfield F) (u b : F), b ≠ 0 →
        (∀ x, 0 < p.wt x → (x-u)/b ∈ K) → K = ⊤) :
    ∃ M : Mix F, Allowed M p := by
  obtain ⟨u,v,ne,hu,hv⟩ := h
  let D := {d : F | 0 < p.wt (u+d)}
  have nz : v-u ≠ 0 := sub_ne_zero.mpr ne.symm
  have b : v-u ∈ D := by simp [D,hv]
  have g (K : Subfield F) (t : ∀ d ∈ D, d/(v-u) ∈ K) : K = ⊤ := by
    rcases gen with h|h
    · exact prime_full h K
    exact h K u (v-u) nz (fun x hx => t (x-u) (by simp [D,hx]))
  let s := univ.filter (fun x => 0 < p.wt x)
  obtain ⟨x,hx,hmin⟩ := exists_min_image s p.wt ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have t : 0 < p.wt x := (mem_filter.mp hx).2
  have a : p.wt x ≤ 1 := (single_le_sum (f:=p.wt) (fun i _ => p.pos i) (mem_univ x)).trans_eq p.total
  have q : 1 ≤ size F := by unfold size;exact_mod_cast Fintype.card_pos (α:=F)
  refine ⟨⟨D,v-u,nz,b,g,p.wt x / size F,div_pos t (size_pos F),
    div_le_one_of_le₀ (a.trans q) (size_pos F).le⟩,?_⟩
  intro d hd
  change size F * (p.wt x / size F) ≤ _
  rw [mul_div_cancel₀ _ (size_pos _).ne']
  refine le_trans ?_ (single_le_sum (f:=fun y => min (p.wt y) (p.wt (y+d)))
    (fun _ _ => le_min (p.pos _) (p.pos _)) (mem_univ u))
  exact le_min (hmin u (mem_filter.mpr ⟨mem_univ _,hu⟩))
    (hmin _ (mem_filter.mpr ⟨mem_univ _,hd⟩))

theorem iid_limit (odd : (2:F) ≠ 0) (p : Dist F)
    (h : ∃ u v, u ≠ v ∧ 0 < p.wt u ∧ 0 < p.wt v)
    (gen : Nat.Prime (Fintype.card F) ∨
      ∀ (K : Subfield F) (u b : F), b ≠ 0 →
        (∀ x, 0 < p.wt x → (x-u)/b ∈ K) → K = ⊤)
    (z : ℕ → F) :
    Tendsto (fun n => mass (entries (fun _ _ => p : Laws F n n)) pm (z n)) atTop
      (𝓝 (1 / size F)) := by
  obtain ⟨M,hM⟩ := iid_mix p h gen
  apply Metric.tendsto_nhds.mpr
  intro a ha
  filter_upwards [uniform_limit M odd (half_pos ha)] with n hn
  rw [Real.dist_eq]
  exact (hn (fun _ _ => p) (fun _ _ => hM) (z n)).trans_lt (half_lt_self ha)

theorem separation {q : ℝ} (h : 1 < q) :
    ∃ α : ℝ, 1/q < α ∧ Tendsto (fun n => 1 - ∏ j ∈ range n, (1 - (1/q)^(j+1)))
      atTop (𝓝 α) := by
  let g (n : ℕ) := ∏ j ∈ range n, (1 - (1/q)^(j+1))
  have a : 0 < 1/q := one_div_pos.mpr (by linarith)
  have b : 1/q < 1 := (div_lt_one (by linarith)).mpr h
  have u (n) : 0 ≤ g n := prod_nonneg fun _ _ => sub_nonneg.mpr (pow_le_one₀ a.le b.le)
  have l : BddBelow (Set.range g) := ⟨0,by rintro _ ⟨n,rfl⟩;exact u n⟩
  have t : Antitone g := by
    apply antitone_nat_of_succ_le
    intro n
    unfold g
    rw [prod_range_succ]
    exact mul_le_of_le_one_right (u n) (sub_le_self _ (pow_nonneg a.le _))
  refine ⟨1 - ⨅ n, g n,?_,tendsto_const_nhds.sub (tendsto_atTop_ciInf t l)⟩
  have w := ciInf_le l 2
  have e : g 2 = (1 - 1/q) * (1 - (1/q)^2) := by simp [g,prod_range_succ]
  rw [e] at w
  linarith [mul_pos (sub_pos.mpr b) (pow_pos a 2)]
