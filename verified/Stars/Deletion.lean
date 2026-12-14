import Stars.Holder
import Stars.Count
noncomputable section
namespace Stars.Host
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Host V E)

omit [Fintype E] in
lemma drop_edge (s : Finset E) (e : E) (x : E → Bool) (h : G.valid s x) :
    G.valid (s.erase e) x := by
  intro i hi
  have sub := G.sub_inc (erase_subset e s) i
  exact ⟨(card_le_card (filter_subset_filter _ sub)).trans (h i hi).1,
    (card_le_card (filter_subset_filter _ sub)).trans (h i hi).2⟩

omit [Fintype E] in
lemma filt_flip (s : Finset E) (e : E) (he : e ∉ s) (x : E → Bool) (b : Bool) :
    s.filter (fun k => flip e x k = b) = s.filter (fun k => x k = b) := by
  apply filter_congr; intro k hk
  have h : k ≠ e := by rintro rfl; contradiction
  simp [flip,shift,h]

omit [Fintype E] in
lemma force (s : Finset E) (e : E) (he : e ∈ s) (hd : 4 ≤ s.card) (x : E → Bool)
    (h : good s x) (k : good s (flip e x)) : False := by
  have d := split_card (s.erase e) x
  rw [card_erase_of_mem he] at d
  have p := not_mem_erase e s
  have p1 := show e ∉ (s.erase e).filter (fun k => x k = true) from
    fun hm => p (mem_filter.mp hm).1
  have p0 := show e ∉ (s.erase e).filter (fun k => x k = false) from
    fun hm => p (mem_filter.mp hm).1
  rw [← insert_erase he] at h k
  unfold good at h k
  have hf : flip e x e = !(x e) := by simp [flip,shift]
  cases c : x e <;>
    simp [filter_insert, hf, c, filt_flip _ _ p, p1, p0] at h k <;> omega

omit [Fintype E] in
lemma drop_flip (s : Finset E) (e : E) (x : E → Bool) (h : G.valid s (flip e x)) :
    G.valid (s.erase e) x := by
  intro i hi
  have k := G.drop_edge _ e _ h i hi
  have p : e ∉ G.inc (s.erase e) i := fun he => (not_mem_erase e s) (mem_filter.mp he).1
  unfold good at k
  rwa [filt_flip _ _ p,filt_flip _ _ p] at k

theorem deletion (s : Finset E) (v : V) (hd : 4 ≤ (G.inc s v).card)
    (e : E) (he : e ∈ G.inc s v) : G.mass s ≤ G.mass (s.erase e) := by
  have point (x : E → Bool) : G.ind s x + G.ind s (flip e x) ≤ G.ind (s.erase e) x := by
    unfold ind
    by_cases h : G.valid s x
    · have k : ¬ G.valid s (flip e x) :=
        fun k => force _ e he hd x (h v (mem_univ _)) (k v (mem_univ _))
      simp [k,h,G.drop_edge _ e _ h]
    · by_cases k : G.valid s (flip e x)
      · simp [k,h,G.drop_flip _ e _ k]
      · simp only [if_neg h, if_neg k,zero_add]; split <;> norm_num
  have r := av_mono point
  rw [av_add, av_flip e (G.ind s), ← two_mul] at r
  have he' := (mem_filter.mp he).1
  unfold mass
  rw [show s.card = (s.erase e).card + 1 from (card_erase_add_one he').symm,
      pow_succ,mul_assoc]
  exact mul_le_mul_of_nonneg_left r (by positivity)
end Stars.Host
