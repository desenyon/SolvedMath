import Stars.Smoothing
import Mathlib.Tactic.LinearCombination

/-! Charge the Hölder loss immediately, pairing configurations that differ
at a single witness sign. No independence assumption on losses is needed. -/
noncomputable section
namespace Stars
open Finset
variable {V : Type} [DecidableEq V] [Fintype V]

omit [Fintype V] in
private lemma split3 (S : Finset V) (h : S.card = 3) (a b : V) (ha : a ∈ S)
    (hb : b ∈ S) (ne : a ≠ b) : ∃ c, a ≠ c ∧ b ≠ c ∧ S = {a,b,c} := by
  have t := mem_erase.mpr ⟨ne.symm,hb⟩
  obtain ⟨c,eq⟩ := card_eq_one.mp
    (show ((S.erase a).erase b).card = 1 by rw [card_erase_of_mem t,card_erase_of_mem ha,h])
  have hc : c ∈ (S.erase a).erase b := by simp [eq]
  exact ⟨c,(mem_erase.mp (mem_erase.mp hc).2).1.symm,(mem_erase.mp hc).1.symm,
    by rw [← eq,insert_erase t,insert_erase ha]⟩

private lemma strict_all (S : Finset V) (h : S.card = 3) (a b : V) (ha : a ∈ S)
    (hb : b ∈ S) (ne : a ≠ b) (x y z : V → ℝ) (hp : ∀ j, 0 < x j) (hz : ∀ j, 0 < z j)
    (sum : ∀ j, x j ^ 3 + y j ^ 3 = 2 * z j ^ 3)
    (other : ∀ j, j ∉ S → x j = y j)
    (types : ∀ j ∈ S, PairType (x j) (y j))
    (mix : ¬(x a = y a ↔ x b = y b)) :
    (∏ j, x j) + (∏ j, y j) ≤ 2 * (193/200) * ∏ j, z j := by
  have fixed (j : V) (hj : j ∉ S) : x j = z j := by
    have k := sum j;rw [← other j hj] at k
    apply le_antisymm
    · apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (hz _).le;linarith
    · apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (hp _).le;linarith
  let T := univ \ S
  have ax : ∏ j ∈ T, x j = ∏ j ∈ T, z j :=
    prod_congr rfl fun j hj => fixed j (mem_sdiff.mp hj).2
  have ay : ∏ j ∈ T, y j = ∏ j ∈ T, z j := by
    rw [← ax];exact prod_congr rfl fun j hj => (other j (mem_sdiff.mp hj).2).symm
  rw [← prod_sdiff (f:=x) (subset_univ S),← prod_sdiff (f:=y) (subset_univ S),
      ← prod_sdiff (f:=z) (subset_univ S),ax,ay,← mul_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun j _ => (hz j).le)
  obtain ⟨c,ac,bc,eq⟩ := split3 S h a b ha hb ne
  have p := strict_three _ _ _ _ _ _ (types a ha) (types b hb)
    (types c (by simp [eq])) mix
  rw [sum a,sum b,sum c] at p
  rw [eq];simp only [prod_insert (by simp [ne,ac] : a ∉ ({b,c} : Finset V)),
    prod_insert (by simp [bc] : b ∉ ({c} : Finset V)),prod_singleton]
  have := hz a
  have := hz b
  have := hz c
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0)
    (mul_nonneg (by norm_num) (mul_nonneg (hz a).le (mul_nonneg (hz b).le (hz c).le)))
  convert p using 1 <;> ring

variable (L : V → Finset V)
def defect (i : V) : Prop :=
  (L i).card = 3 ∧ (∀ j ∈ L i, (L j).card = 3) ∧
    ∃ a ∈ L i, ∃ b ∈ L i, ∃ t ∈ L a, t ∉ L b

def packing (s : Finset V) : Prop :=
  (∀ i ∈ s, defect L i) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (L i) (L j)

variable (d : ∀ i, (L i).card ≤ 3) (sy : ∀ i j, i ∈ L j → j ∈ L i)
include d sy
lemma total_loss (s : Finset V) (i : V) (hi : i ∉ s) (p : packing L (insert i s)) :
    total L s ≤ (993/1000) * total L (insert i s) := by
  have m := mem_insert_self i s
  obtain ⟨deg,full,a,ha,b,hb,t,ta,tb⟩ := p.1 i m
  have ab : a ≠ b := fun e => tb (e ▸ ta)
  have ti : t ≠ i := fun e => tb (e.symm ▸ sy _ _ hb)
  have fixed (j) (hj : j ∈ L i) (x) : avgF L s x j = localF (L j) x := by
    apply avgF_fixed; intro k hk r
    exact disjoint_left.mp (p.2 i m k (mem_insert_of_mem hk) (ne_of_mem_of_not_mem hk hi).symm)
      hj (sy _ _ r)
  let A (x) := W L s x + W L s (flip i x)
  let B (x) := W L (insert i s) x
  have cut (x) (bad : ¬(flatAt (L a) i x ↔ flatAt (L b) i x)) :
      A x ≤ 2*(193/200)*B x := by
    apply strict_all (L i) deg a b ha hb ab _ _ _ (avgF_pos L s x)
      (avgF_pos L (insert i s) x) (avgF_step L s i hi x)
      (fun j hj => (avgF_flip L s i j (fun k => hj (sy _ _ k)) x).symm)
    · intro j hj;rw [fixed _ hj,fixed _ hj]
      exact factor_tuple _ _ (sy _ _ hj) (full j hj) x
    · rw [fixed _ ha,fixed _ ha,fixed _ hb,fixed _ hb];exact bad
  have usual (x) : A x ≤ 2 * B x := W_step L d sy _ i hi x
  have pair (x) : A x + A (flip t x) ≤ (2*(993/1000))*(B x+B (flip t x)) := by
    by_cases h : flatAt (L a) i x ↔ flatAt (L b) i x
    · have tr : flatAt (L b) i (flip t x) ↔ flatAt (L b) i x := by
        have comm : flip i (flip t x) = flip t (flip i x) := by
          funext j; simp [flip,shift,Bool.xor_left_comm]
        unfold flatAt;rw [comm,local_flip _ t tb,local_flip _ t tb]
      have k : ¬(flatAt (L a) i (flip t x) ↔ flatAt (L b) i (flip t x)) := by
        rw [toggles _ _ _ (sy _ _ ha) ta ti (full _ ha),tr,h];tauto
      have q : B x ≤ 4 * B (flip t x) := W_flip L d sy _ t x
      linear_combination usual x + cut (flip t x) k + (7/500)*q
    · have q : B (flip t x) ≤ 4 * B x := by
        have e : flip t (flip t x) = x := by funext j;simp [flip,shift]
        simpa only [B,e] using W_flip L d sy (insert i s) t (flip t x)
      linear_combination cut x h + usual (flip t x) + (7/500)*q
  have z := av_mono pair
  rw [av_add,av_flip t A,av_mul,av_add B _,av_flip t B] at z
  unfold A B at z
  rw [av_add,av_flip i (W L s)] at z
  unfold total;linarith

lemma packed_bound (s : Finset V) (p : packing L s) :
    (av fun x => ∏ j, localF (L j) x)^3 ≤ (993/1000:ℝ)^(3*s.card) *
        ∏ j, av (fun x => localF (L j) x ^ 3) := by
  have q : total L ∅ ≤ (993/1000:ℝ)^s.card * total L s := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have sub := subset_insert i s
      have r : packing L s := ⟨fun j h => p.1 j (sub h),fun j h k t => p.2 j (sub h) k (sub t)⟩
      rw [card_insert_of_not_mem hi,pow_succ,mul_assoc]
      exact (ih r).trans (mul_le_mul_of_nonneg_left (total_loss L d sy s i hi p) (by positivity))
  have fst : total L ∅ = av (fun x => ∏ j, localF (L j) x) := by
    apply cong; intro x; apply prod_congr rfl;intro j _
    exact avgF_fixed L ∅ j (by simp) _
  have last : total L univ ^ 3 = ∏ j, av (fun x => localF (L j) x ^ 3) := by
    have e (x) : W L univ x = ∏ j, rt (av fun y => localF (L j) y ^ 3) := by
      simp [W,avgF,part,show ∀ x y : V → Bool, mix univ x y = y from by
        intro u v;funext j;simp [mix]]
    unfold total; rw [funext e, av_const, ← prod_pow]
    apply prod_congr rfl; intro j _
    exact rt_cube (av_nn fun x => pow_nonneg (local_pos _ _).le _)
  have c := q.trans (mul_le_mul_of_nonneg_left (total_mono L d sy s univ (subset_univ _))
    (by positivity))
  rw [fst] at c
  have r := pow_le_pow_left₀ (av_nn fun x => prod_nonneg fun j _ => (local_pos _ _).le) c 3
  rwa [mul_pow,last,← pow_mul,Nat.mul_comm s.card] at r
end Stars
