module
public import D.Board

@[expose] public section
noncomputable section
namespace Dyadic
open Equiv Finset
open scoped Classical
abbrev Rows (n : ℕ) := Fin (n+1)
abbrev Rect (n : ℕ) := M (Rows n) (Fin n)
abbrev Marks (n : ℕ) := Ed (Rows n) (Fin n)

variable {n : ℕ} {A : Rect n} {R : Marks n} {c i : Rows n}

def extenders (R : Marks n) :=
  univ.filter fun σ : Perm (Rows n) => ∀ p ∈ R, σ p.2.castSucc = p.1

theorem in_ext {σ : Perm (Rows n)} :
    σ ∈ extenders R ↔ ∀ p ∈ R, σ p.2.castSucc = p.1 := by simp [extenders]

theorem divide (g : Fits A univ univ R) (hc : ∀ p ∈ R, p.2.castSucc ≠ c)
    (hi : ∀ p ∈ R, p.1 ≠ i) :
    #(extenders R) = (n+1-#R) * #((extenders R).filter fun σ => σ c = i) := by
  let S := univ \ R.image Prod.fst
  have u : i ∈ S := mem_sdiff.mpr ⟨mem_univ _,fun h => by
    obtain ⟨p,m,e⟩ := mem_image.mp h
    exact hi p m e⟩
  have f (r : Rows n) (_hr : r ∈ S) (s : Rows n) (hs : s ∈ S) :
      Set.MapsTo (fun σ : Perm (Rows n) => (swap r s)*σ)
        ↑((extenders R).filter fun σ => σ c = r)
        ↑((extenders R).filter fun σ => σ c = s) := by
    intro σ h
    obtain ⟨a,b⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨in_ext.mpr ?_,by simp [b]⟩
    intro p m
    rw [Perm.mul_apply,in_ext.mp a p m]
    have l : p.1 ∈ R.image Prod.fst := mem_image_of_mem _ m
    exact swap_apply_of_ne_of_ne (fun e => (mem_sdiff.mp _hr).2 (e ▸ l))
      (fun e => (mem_sdiff.mp hs).2 (e ▸ l))
  have equal (r : Rows n) (hr : r ∈ S) :
      #((extenders R).filter fun σ => σ c = r) =
        #((extenders R).filter fun σ => σ c = i) := by
    exact le_antisymm (card_le_card_of_injOn _ (f r hr i u) (mul_right_injective _).injOn)
      (card_le_card_of_injOn _ (f i u r hr) (mul_right_injective _).injOn)
  have t : ∀ σ ∈ extenders R, σ c ∈ S := by
    intro σ m
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro e
    obtain ⟨p,h,a⟩ := mem_image.mp e
    exact hc p h (σ.injective ((in_ext.mp m p h).trans a))
  have h := sum_fiberwise_of_maps_to (g:=fun σ : Perm (Rows n) => σ c) t (fun _ => 1 : _ → ℕ)
  have b : #S = n+1-#R := by
    rw [show S= _ from rfl,card_sdiff_of_subset (subset_univ _),card_univ,
      card_image_of_injOn (show Set.InjOn Prod.fst ↑R from fun _ a _ b => g.row _ a _ b)]
    simp [Rows]
  simp only [sum_const, smul_eq_mul, Nat.mul_one] at h
  rw [← h,sum_congr rfl equal,sum_const,b,smul_eq_mul]

theorem ext_card (h : Fits A univ univ R) : #(extenders R) = (n+1-#R).factorial := by
  induction R using Finset.induction_on with
  | empty => simp [extenders,Fintype.card_perm,Rows]
  | @insert p R hR ih =>
    have g : Fits A univ univ R :=
      ⟨fun q m => h.allow q (mem_insert_of_mem m),
       fun q m r w => h.row q (mem_insert_of_mem m) r (mem_insert_of_mem w),
       fun q m r w => h.col q (mem_insert_of_mem m) r (mem_insert_of_mem w)⟩
    have a : #R ≤ n := by simpa using g.bound
    have e := divide (c:=p.2.castSucc) (i:=p.1) g
      (fun q m l => hR ((h.col _ (mem_insert_of_mem m) _ (mem_insert_self _ _)
        (Fin.castSucc_inj.mp l)) ▸ m))
      (fun q m l => hR ((h.row _ (mem_insert_of_mem m) _ (mem_insert_self _ _) l) ▸ m))
    have v : extenders (insert p R) = (extenders R).filter (fun σ => σ p.2.castSucc=p.1) := by
      ext
      simp [in_ext,and_comm]
    rw [v,card_insert_of_notMem hR]
    rw [ih g,show n+1-#R=n+1-(#R+1)+1 by omega,Nat.factorial_succ] at e
    exact Nat.eq_of_mul_eq_mul_left (by omega) e.symm

def pinned (i : Rows n) (R : Marks n) :=
  (extenders R).filter fun σ => σ (Fin.last n) = i

theorem pin_card (h : Fits A (univ.erase i) univ R) :
    #(pinned i R) = (n-#R).factorial := by
  have a : #R ≤ n := by simpa using h.bound
  have g := h.restrict (erase_subset _ _) (Subset.refl _)
  have e := divide g (fun p _ => Fin.castSucc_ne_last p.2) (g.avoid.mp h)
  rw [ext_card g,show n+1-#R=n-#R+1 by omega,Nat.factorial_succ] at e
  exact Nat.eq_of_mul_eq_mul_left (by omega) e.symm
