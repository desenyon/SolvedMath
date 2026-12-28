module
public import E.Quad

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical
variable {I J Y : Type} [Fintype I] [Fintype J] [DecidableEq J] (M : Mix)

theorem pull {R : Type} [Fintype R] [Fintype Y] (p : J → Dist R) (g : (J → R) → Y)
    {e : ℝ} (he : 0 < e) {f : I → J} (hf : Injective f) :
    ∃ G : Finset I, Fintype.card I ≤ G.card + M.bound e ∧
      ∀ i ∈ G, f i ∈ regular M p g e := by
  let S := regular M p g e
  let G := univ.filter fun i => f i ∈ S
  have w := many_regular M p g he
  have u : (univ \ G).card ≤ (univ \ S).card := by
    refine card_le_card_of_injOn f ?_ hf.injOn
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun h =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  rw [card_sdiff_of_subset (subset_univ _),card_sdiff_of_subset (subset_univ _),
    card_univ,card_univ] at u
  refine ⟨G,?_,fun _ h => (mem_filter.mp h).2⟩
  unfold S at u
  omega

def Mix.c := max (3/4:ℝ) M.rho
theorem Mix.c_nn : 0 ≤ M.c := M.rho_nn.trans (le_max_right _ _)
theorem Mix.c_lt : M.c < 1 := max_lt (by norm_num) M.rho_lt

variable {V R : Type} [Fintype V] [DecidableEq V] [CommRing R] {r s : ℕ}
    {x : V} {C D : Finset V} (W : AddSubgroup R) (A : Weights V R)

omit [Fintype V] in
theorem dirs_inj (hx : x ∉ C ∪ D) (h : Disjoint C D) :
    Injective (fun i : D => insert x (insert i.val C)) := by
  intro i j e
  have a (i : D) : x ∉ insert i.val C := fun g => hx (extends_core _ _ i g)
  exact Subtype.ext ((insert_inj (away_core h i)).mp (same_insert (a i) (a j) e))

theorem slice_zero (c : C.card = r) (h : Disjoint C D) (z : Bad r s W D A) (i : D) :
    slice r s W C D A i = 0 := by
  funext S
  change coef r W A (insert i.val C) S.val = 0
  unfold coef
  split
  · rename_i t
    apply (tag_zero W _).mpr
    apply z
    · intro y hy
      obtain ⟨u,v⟩ := mem_sdiff.mp hy
      have k := (mem_powersetCard.mp S.property).1 u
      exact (mem_union.mp k).resolve_left (fun g => v (mem_insert_of_mem g))
    · rw [card_sdiff_of_subset t,(mem_powersetCard.mp S.property).2,
        card_insert_of_notMem (away_core h i),c,Nat.add_sub_cancel]
  rfl

variable [Fintype R] (p : Weights V (Dist R)) (hp : ∀ E, Allowed M (p E))
include hp

theorem slice_bound (hx : x ∉ C ∪ D) (G : Finset D) (h : Isolated r s W C D A G) :
    pr (joint p) (fun X => obs r s W (C ∪ D) x A X ∈ G.image (slice r s W C D A)) ≤ M.rho := by
  obtain ⟨I,hi,ci,S,nz,g⟩ := h
  let y := obs r s W (C ∪ D) x A
  have u (X) (hX : y X ∈ G.image (slice r s W C D A)) : y X S = 0 := by
    obtain ⟨i,gi,t⟩ := mem_image.mp hX
    rw [← t,g i gi]
  apply event_coord M p hp (insert x I)
  intro X a h₁ h₂
  have e := congrFun (obs_step (s:=s) W A X hx hi ci a) S
  unfold y at u
  rw [Pi.add_apply,u _ h₁,u _ h₂,zero_add] at e
  exact nz e.symm

theorem local_good (hx : x ∉ C ∪ D) (dis : Disjoint C D) (c : C.card = r)
    (d : s+2 ≤ D.card) (odd : Decays r W) (z : ¬Bad r s W D A) {e : ℝ} (he : 0 < e) :
    size D ^ 2 * mass (joint p) (obs r s W (C ∪ D) x A) 0 ≤
      M.c * hits (slice r s W C D A) + 3*e*size D ^ 2 + 2*M.bound e*size D := by
  let y := obs r s W (C ∪ D) x A
  let v := slice r s W C D A
  obtain ⟨G,g,t⟩ := pull M p y he (dirs_inj hx dis)
  let S := G.image v
  have st : Stable (joint p) y S e := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact smooth M p y hp he (t _ hi) _ (fun X a =>
      obs_step W A X hx (extends_core C D i) (by rw [card_insert_of_notMem (away_core dis i),c]) a)
  refine contract (p:=mass (joint p) y 0) v G g he M.c_nn (pr_le _ _) ?_
  by_cases b : Isolated r s W C D A G
  · have l := slice_bound M W A p hp hx G b
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (show e ≤ 3*e by linarith) _)
      (Nat.cast_nonneg S.card)).trans (st.direct.trans (l.trans (le_max_right _ _)))
  have hr : r=0 := by by_contra w;exact b (isolated_higher W A G d z dis c w)
  have w : ∃ i ∈ G, ∃ j ∈ G, ∃ U ⊆ D, U.card = s+2 ∧ cross r W U A i.val j.val ≠ 0 := by
    by_contra! u
    exact b (isolated_graph W A G d z dis c u)
  obtain ⟨i,hi,j,hj,U,hu,cu,nz⟩ := w
  have k := st.pack he (u:=v i) (v:=v j) (mem_image_of_mem v hi) (mem_image_of_mem v hj)
    (avoid W A dis c hu cu (odd.2 hr) G i j nz)
  exact k.trans (le_max_left _ _)

theorem point (hx : x ∉ C ∪ D) (dis : Disjoint C D) (c : C.card = r)
    (d : s+2 ≤ D.card) (odd : Decays r W) {e : ℝ} (he : 0 < e) :
    size D ^ 2 * pr (joint p) (fun X =>
        Bad r (s+(r+2)) W (insert x (C ∪ D)) (expose x A X)) ≤
      M.c * hits (slice r s W C D A) + (1-M.c)*size D ^ 2 * ind (Bad r s W D A)
        + 3*e*size D ^ 2 + 2*M.bound e*size D := by
  by_cases z : Bad r s W D A
  · have w : hits (slice r s W C D A) = size D ^ 2 := by
      simp [hits,slice_zero W A c dis z,size,sq]
    rw [yes z,w]
    apply le_trans (mul_le_mul_of_nonneg_left (pr_le _ _) (sq_nonneg _))
    have h : 0 ≤ size D := Nat.cast_nonneg _
    linarith [show 0 ≤ 3*e*size D^2 by positivity,show 0 ≤ (2:ℝ)*M.bound e*size D by positivity]
  rw [no z,mul_zero,add_zero]
  apply le_trans _ (local_good M W A p hp hx dis c d odd z he)
  exact mul_le_mul_of_nonneg_left (pr_mono _ (fun X h => bad_obs W A X hx h)) (sq_nonneg _)
