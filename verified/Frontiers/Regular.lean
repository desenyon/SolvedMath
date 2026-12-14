import Frontiers.Rigidity
import Frontiers.Components

noncomputable section
namespace Four
open Finset Stars
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Host V E) (s : Finset E)

lemma num_pos (d : ℕ) (h : d ≤ 5) : 0 < (num d : ℝ) / den d := by
  have a : 0 < num d := by interval_cases d <;> decide +kernel
  unfold den;positivity

lemma num_lt (d : ℕ) (h : d < 5) : (num d : ℝ) / den d < 384080 := by
  rw [div_lt_iff₀ (show 0 < (den d : ℝ) by unfold den;positivity)]
  have a := strict
  simp only [rg,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,decide_eq_true_eq] at a
  exact_mod_cast a d (by omega)

theorem regular (hd : ∀ i, (G.inc s i).card ≤ 5)
    (eq : 384080 ^ Fintype.card V ≤ G.mass4 s ^ 10) : ∀ i, (G.inc s i).card = 5 := by
  intro i
  by_contra h
  have p := prod_lt_prod (s:=univ) (fun l _ => num_pos _ (hd l)) (fun l _ => num_bound _ (hd l))
    ⟨i,mem_univ _,num_lt _ (lt_of_le_of_ne (hd i) h)⟩
  rw [prod_const,card_univ] at p
  exact (not_lt_of_ge (eq.trans (subset_bound G s hd))) p

omit [Fintype V] in
lemma pair_eval (r : Finset V) (i t j : V) (d : r.card = 5) (hi : i ∈ r)
    (ht : t ≠ i) (c : Label) :
    L r j (mix {i} (fun v => if v = t then 0 else 2) (fun _ => c)) =
      if t ∈ r then 1 + spin c / 5 else 1 := by
  let x : V → Label := mix {i} (fun v => if v = t then 0 else 2) (fun _ => c)
  have p (w : ℝ) : side r x w = (1 + spin c * w) * (if t ∈ r then 1 + w else 1) := by
    rw [side,← mul_prod_erase _ _ hi]
    have h : x i = c := by simp [x,mix]
    rw [h];congr 1
    by_cases htr : t ∈ r
    · rw [if_pos htr,prod_eq_single_of_mem t (mem_erase.mpr ⟨ht,htr⟩)]
      · simp [x,mix,ht,spin]
      · intro l hl hn;simp [x,mix,(mem_erase.mp hl).1,hn,spin]
    · rw [if_neg htr];apply prod_eq_one
      intro l hl
      have hn : l ≠ t := by rintro rfl;exact htr (mem_erase.mp hl).2
      simp [x,mix,(mem_erase.mp hl).1,hn,spin]
  change L r j x = _
  rw [eval_L,d,p,p]
  by_cases h : t ∈ r <;> norm_num [evalSpin,bias,h] <;> ring

omit [Fintype E] [DecidableEq E] in
theorem different (d : ∀ i, (G.inc s i).card = 5)
    (i j k t : V) (hj : j ∈ G.nb s i) (hk : k ∈ G.nb s i)
    (ht : t ∈ G.nb s j) (hn : t ∉ G.nb s k) :
    (av fun x => ∏ l, L (G.nb s l) l x)^5 < ∏ l, av (fun x => L (G.nb s l) l x^5) := by
  have ds (v) : (G.nb s v).card = 5 := by rw [deg,d]
  have r (v) : reads G s v = G.nb s v := by simp [reads,ds]
  have ti : t ≠ i := by rintro rfl;exact hn (G.neigh_symm _ _ _ hk)
  refine readStrict _ (fun l => L_pos _ _) (reads G s) (by intro v;rw [r,ds])
    (local_L G s) i (by rw [r,ds]) j k (by rwa [r]) (by rwa [r])
    (fun v => if v = t then 0 else 2) (fun _ => 0) (fun _ => 2) ?_
  rw [pair_eval _ i t j (ds _) (G.neigh_symm _ _ _ hj) ti,
      pair_eval _ i t k (ds _) (G.neigh_symm _ _ _ hk) ti,
      pair_eval _ i t j (ds _) (G.neigh_symm _ _ _ hj) ti,
      pair_eval _ i t k (ds _) (G.neigh_symm _ _ _ hk) ti]
  norm_num [ht,hn,spin]

theorem reduced_blocks (hd : ∀ i, (G.inc s i).card ≤ 5)
    (eq : 384080 ^ Fintype.card V ≤ G.mass4 s ^ 10) : ∀ i, Four.covered (G.nb s) i := by
  have d := regular G s hd eq
  have ds (v) : (G.nb s v).card = 5 := by rw [deg,d]
  have sub (i j k : V) (hj : j ∈ G.nb s i) (hk : k ∈ G.nb s i) :
      G.nb s j ⊆ G.nb s k := by
    intro t ht
    by_contra hn
    have p : 0 < (∏ l, weight (G.inc s l).card)^5 := by
      apply pow_pos;apply prod_pos;intro l _;rw [d];norm_num [weight,A,base]
    have z := pow_le_pow_left₀ (sq_nonneg _) (before_fifth G s hd) 5
    rw [mul_pow,← pow_mul] at z
    have b := z.trans_lt (mul_lt_mul_of_pos_left (different G s d i j k t hj hk ht hn) p)
    rw [← prod_pow,← prod_mul_distrib] at b
    simp_rw [weighted] at b
    have h := b.trans_le (prod_le_prod (fun l _ => (num_pos _ (hd l)).le)
      (fun l _ => num_bound _ (hd l)))
    rw [prod_const,card_univ] at h
    exact (not_lt_of_ge eq) h
  have same (i j k : V) (hj : j ∈ G.nb s i) (hk : k ∈ G.nb s i) :
      G.nb s j = G.nb s k := Subset.antisymm (sub i j k hj hk) (sub i k j hk hj)
  intro i
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (G.nb s i).card by rw [ds];decide)
  have hi := G.neigh_symm _ _ _ hj
  refine ⟨G.nb s j,G.nb s i,hi,ds _,ds _,?_,fun k hk => same j k i hk hi,
    fun k hk => same i k j hk hj⟩
  exact disjoint_left.mpr fun k h g => loop G s k (by rw [same j k i h hi];exact g)
end Four
