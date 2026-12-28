module
public import E.Merge

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical

variable {V R : Type} [CommRing R] (W : AddSubgroup R)
def tag (a : R) : R ⧸ W := QuotientAddGroup.mk' W a

theorem tag_add (a b : R) : tag W (a+b) = tag W a + tag W b :=
  map_add (QuotientAddGroup.mk' W) _ _
theorem tag_sub (a b : R) : tag W (a-b) = tag W a - tag W b :=
  map_sub (QuotientAddGroup.mk' W) _ _
theorem tag_zero (a : R) : tag W a = 0 ↔ a ∈ W := QuotientAddGroup.eq_zero_iff _

variable [Fintype V] [DecidableEq V] {S I U : Finset V} {x : V} {r s : ℕ}
    (A X : Weights V R)

omit [DecidableEq V] in
def Bad (r s : ℕ) (W : AddSubgroup R) (U : Finset V) (A : Weights V R) :=
  ∀ S ⊆ U, S.card = s → pm (r+2) A S ∈ W

def expose (x : V) (A X : Weights V R) : Weights V R :=
  fun E => if x ∈ E then X E else A E

theorem off (h : x ∉ S) : pm r (expose x A X) S = pm r A S :=
  pm_congr fun _ t => ite_eq_right (fun a => h (t a))

theorem expose_star (hx : x ∉ S) :
    pm (r+2) (expose x A X) (insert x S) =
      ∑ I ∈ S.powersetCard (r+1), X (insert x I) * pm (r+2) A (S \ I) := by
  rw [star _ hx]
  apply sum_congr rfl
  intro I _
  rw [off A X (show x ∉ S \ I from fun h => hx (mem_sdiff.mp h).1)]
  simp [expose]

omit [Fintype V] in
theorem same_insert {T : Finset V} (h : x ∉ I) (g : x ∉ T)
    (e : insert x I = insert x T) : I = T := by
  have a := congrArg (fun S => erase S x) e
  simpa only [erase_insert h,erase_insert g] using a

def coef (r : ℕ) (W : AddSubgroup R) (A : Weights V R) (I S : Finset V) :=
  if I ⊆ S then tag W (pm (r+2) A (S \ I)) else 0

theorem expose_step (hx : x ∉ S) (hi : x ∉ I) (hc : I.card = r+1) (a : R) :
    tag W (pm (r+2) (expose x A (update X (insert x I) (a+1))) (insert x S)) =
      tag W (pm (r+2) (expose x A (update X (insert x I) a)) (insert x S)) +
        coef r W A I S := by
  rw [expose_star _ _ hx,expose_star _ _ hx,← sub_eq_iff_eq_add',← tag_sub,← sum_sub_distrib]
  have w (T : Finset V) (ht : T ∈ S.powersetCard (r+1)) (ne : T ≠ I) :
      update X (insert x I) (a+1) (insert x T) * pm (r+2) A (S \ T) -
      update X (insert x I) a (insert x T) * pm (r+2) A (S \ T) = 0 := by
    have e : insert x T ≠ insert x I := fun u =>
      ne (same_insert (mt (@(mem_powersetCard.mp ht).1 x) hx) hi u)
    rw [update_of_ne e,update_of_ne e,sub_self]
  by_cases b : I ⊆ S
  · rw [sum_eq_single_of_mem I (mem_powersetCard.mpr ⟨b,hc⟩) w]
    simp [coef,b,add_mul]
  rw [sum_eq_zero (fun T ht => w T ht (fun e => b (e ▸ (mem_powersetCard.mp ht).1)))]
  simp [coef,b,tag_zero]

abbrev Places (r s : ℕ) (U : Finset V) := ↥(U.powersetCard (s+(r+1)))

def obs (r s : ℕ) (W : AddSubgroup R) (U : Finset V) (x : V)
    (A X : Weights V R) (S : Places r s U) :=
  tag W (pm (r+2) (expose x A X) (insert x S.val))

def vec (r s : ℕ) (W : AddSubgroup R) (U : Finset V)
    (A : Weights V R) (I : Finset V) (S : Places r s U) :=
  coef r W A I S.val

theorem obs_step (hx : x ∉ U) (hi : I ⊆ U) (hc : I.card = r+1) (a : R) :
    obs r s W U x A (update X (insert x I) (a+1)) =
      obs r s W U x A (update X (insert x I) a) + vec r s W U A I := by
  funext S
  exact expose_step W A X (mt (@(mem_powersetCard.mp S.property).1 x) hx) (mt (@hi x) hx) hc a

theorem bad_obs (hx : x ∉ U) (h : Bad r (s+(r+2)) W (insert x U) (expose x A X)) :
    obs r s W U x A X = 0 := by
  funext S
  have ⟨hs,c⟩ := mem_powersetCard.mp S.property
  exact (tag_zero _ _).mpr (h _ (insert_subset_insert _ hs)
    (by rw [card_insert_of_notMem (mt (@hs x) hx),c];omega))

theorem bad_old (hx : x ∉ U) (h : Bad r s W (insert x U) (expose x A X)) :
    Bad r s W U A := by
  intro T t c
  rw [← off A X (mt (@t x) hx)]
  exact h T (t.trans (subset_insert _ _)) c
