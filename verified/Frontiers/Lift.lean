import Frontiers.Switch
import Stars.Deletion
/-! The counting problem. For a partial edge set the uniform average
ignores the unused edge signs. On the full graph we count4 actual functions. -/
noncomputable section
namespace Stars.Host
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Host V E)

def good4 (s : Finset E) (x : E → Bool) :=
  (s.filter (fun e => x e = true)).card ≤ 3 ∧ (s.filter (fun e => x e = false)).card ≤ 3
instance (s : Finset E) (x : E → Bool) : Decidable (good4 s x) := by unfold good4;infer_instance

def valid4 (s : Finset E) (x : E → Bool) : Prop :=
  ∀ i ∈ (univ : Finset V), good4 (G.inc s i) x
instance (s : Finset E) (x : E → Bool) : Decidable (G.valid4 s x) := by unfold valid4; infer_instance
def ind4 (s : Finset E) (x : E → Bool) : ℝ := if G.valid4 s x then 1 else 0
def mass4 (s : Finset E) : ℝ := 2 ^ s.card * av (G.ind4 s)
def count4 : ℕ := (univ.filter (G.valid4 univ)).card

omit [Fintype E] [DecidableEq E] in
lemma ind_eq4 (s : Finset E) (x : E → Bool) :
    G.ind4 s x = ∏ i, if good4 (G.inc s i) x then (1:ℝ) else 0 := by
  simp only [ind4,valid4,prod_boole]
  split <;> simp_all

lemma mass_univ4 : G.mass4 univ = G.count4 := by
  unfold mass4 av ind4 count4
  rw [sum_boole,card_univ,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_comm,div_mul_cancel₀ _ (by positivity)]

lemma mass_nn4 (s : Finset E) : 0 ≤ G.mass4 s :=
  mul_nonneg (by positivity) (av_nn fun _ => by unfold ind4; split <;> norm_num)
omit [Fintype E] in
lemma drop_edge4 (s : Finset E) (e : E) (x : E → Bool) (h : G.valid4 s x) :
    G.valid4 (s.erase e) x := by
  intro i hi
  have sub := G.sub_inc (erase_subset e s) i
  exact ⟨(card_le_card (filter_subset_filter _ sub)).trans (h i hi).1,
    (card_le_card (filter_subset_filter _ sub)).trans (h i hi).2⟩

omit [Fintype E] in
lemma filt_flip4 (s : Finset E) (e : E) (he : e ∉ s) (x : E → Bool) (b : Bool) :
    s.filter (fun k => flip e x k = b) = s.filter (fun k => x k = b) := by
  apply filter_congr; intro k hk
  have h : k ≠ e := by rintro rfl; contradiction
  simp [flip,shift,h]

omit [Fintype E] in
lemma force4 (s : Finset E) (e : E) (he : e ∈ s) (hd : 6 ≤ s.card) (x : E → Bool)
    (h : good4 s x) (k : good4 s (flip e x)) : False := by
  have d := split_card (s.erase e) x
  rw [card_erase_of_mem he] at d
  have p := not_mem_erase e s
  have p1 := show e ∉ (s.erase e).filter (fun k => x k = true) from
    fun hm => p (mem_filter.mp hm).1
  have p0 := show e ∉ (s.erase e).filter (fun k => x k = false) from
    fun hm => p (mem_filter.mp hm).1
  rw [← insert_erase he] at h k
  unfold good4 at h k
  have hf : flip e x e = !(x e) := by simp [flip,shift]
  cases c : x e <;>
    simp [filter_insert, hf, c, filt_flip4 _ _ p, p1, p0] at h k <;> omega

omit [Fintype E] in
lemma drop_flip4 (s : Finset E) (e : E) (x : E → Bool) (h : G.valid4 s (flip e x)) :
    G.valid4 (s.erase e) x := by
  intro i hi
  have k := G.drop_edge4 _ e _ h i hi
  have p : e ∉ G.inc (s.erase e) i := fun he => (not_mem_erase e s) (mem_filter.mp he).1
  unfold good4 at k
  rwa [filt_flip4 _ _ p,filt_flip4 _ _ p] at k

theorem deletion4 (s : Finset E) (v : V) (hd : 6 ≤ (G.inc s v).card)
    (e : E) (he : e ∈ G.inc s v) : G.mass4 s ≤ G.mass4 (s.erase e) := by
  have point (x : E → Bool) : G.ind4 s x + G.ind4 s (flip e x) ≤ G.ind4 (s.erase e) x := by
    unfold ind4
    by_cases h : G.valid4 s x
    · have k : ¬ G.valid4 s (flip e x) :=
        fun k => force4 _ e he hd x (h v (mem_univ _)) (k v (mem_univ _))
      simp [k,h,G.drop_edge4 _ e _ h]
    · by_cases k : G.valid4 s (flip e x)
      · simp [k,h,G.drop_flip4 _ e _ k]
      · simp only [if_neg h, if_neg k,zero_add]; split <;> norm_num
  have r := av_mono point
  rw [av_add, av_flip e (G.ind4 s), ← two_mul] at r
  have he' := (mem_filter.mp he).1
  unfold mass4
  rw [show s.card = (s.erase e).card + 1 from (card_erase_add_one he').symm,
      pow_succ,mul_assoc]
  exact mul_le_mul_of_nonneg_left r (by positivity)

lemma count4_eq : G.count4 = Palette.count Bool 3 G := by
  unfold count4 Palette.count
  congr 1
  apply filter_congr; intro x _
  simp [valid4,good4,Palette.valid,Bool.forall_bool,and_comm]

omit [Fintype E] [DecidableEq E] in
lemma red_eq (s : Finset E) (x : E → Bool) :
    Four.red s x = if good4 s x then 1 else 0 := by
  have h := split_card s x
  unfold good4 Four.red Four.ok Ice.ones
  split <;> split <;> first | norm_num1; done | omega

omit [Fintype E] [DecidableEq E] in
lemma factor4 (s : Finset E) (x : E → Bool) : G.ind4 s x = ∏ i, Four.red (G.inc s i) x := by
  simp_rw [red_eq,ind_eq4]

theorem reduce4 (s : Finset E) :
    ∃ t ⊆ s, (∀ i, (G.inc t i).card ≤ 5) ∧ G.mass4 s ≤ G.mass4 t := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∀ i, (G.inc s i).card ≤ 5
    · exact ⟨s, Subset.refl _,h,le_rfl⟩
    push_neg at h
    obtain ⟨i,hi⟩ := h
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (G.inc s i).card by omega)
    obtain ⟨t,ht,d,r⟩ := ih (s.erase e) (erase_ssubset (mem_filter.mp he).1)
    exact ⟨t,ht.trans (erase_subset _ _),d,(G.deletion4 s i hi e he).trans r⟩

open Four

/-- Corrected comparison on any edge subset of maximum degree five.
H is four times the paper's corrected local function. -/
theorem cover4 (s : Finset E) (hd : ∀ i, (G.inc s i).card ≤ 5) :
    (4:ℝ)^Fintype.card V * av (G.ind4 s)^2 ≤ av (fun x => av (correction G s x)) := by
  let L (x y : Signs E) := ∏ i, 4 * red (G.inc s i) x * red (G.inc s i) y
  have a (x y) : L x y = 4^Fintype.card V * G.ind4 s x * G.ind4 s y := by
    simp only [L,prod_mul_distrib,prod_const,card_univ,factor4]
  have b : (av fun x => av (L x)) = 4^Fintype.card V * av (G.ind4 s)^2 := by
    have e (x) : av (L x) = 4^Fintype.card V * G.ind4 s x * av (G.ind4 s) := by
      rw [← av_mul];exact Stars.cong (a x)
    simp_rw [e,av_rmul,av_mul];ring
  rw [← b,reindex L,reindex (correction G s)]
  exact av_mono fun d => av_mono fun y => conditioned G s hd d y

/-- Paper 13 through Lemma 2, starting from the actual count on G. -/
theorem lifted4 :
    ∃ s : Finset E, (∀ i, (G.inc s i).card ≤ 5) ∧
    (4:ℝ)^Fintype.card V * (Palette.count Bool 3 G : ℝ)^2 ≤
      (2^s.card : ℝ)^2 * av (fun x => av (correction G s x)) := by
  obtain ⟨s,_,hd,h⟩ := G.reduce4 univ
  rw [G.mass_univ4,G.count4_eq] at h
  refine ⟨s,hd,?_⟩
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (by positivity)).trans ?_
  rw [mass4,mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (G.cover4 s hd) (by positivity)
end Stars.Host
