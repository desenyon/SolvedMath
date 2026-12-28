module
public import N.Star
public import N.Slots

@[expose] public section
noncomputable section
namespace Binary
open Finset
open scoped Classical

variable {d r n : ℕ} {B : Set (Space d)} (L : Frame B r n)

theorem route_exists (r : ℕ) (H : Finset (Fin n)) (p : H ≠ univ) :
    ∃ f : Space r ↪ Family n r, ∀ y, ∃ i ∈ (f y).1, H = (f y).1.erase i := by
  obtain ⟨g⟩ := room r H p
  have t (y : Space r) : (g y).1.val ∉ H := mem_compl.mp (g y).1.property
  let f : Space r → Family n r := fun y =>
    ⟨insert (g y).1.val H,⟨(g y).2.val,by rw [card_insert_of_notMem (t y)];exact (g y).2.isLt⟩⟩
  have u : Function.Injective f := by
    intro x y e
    apply g.injective
    apply Prod.ext
    · apply Subtype.ext
      have k : insert (g x).1.val H = insert (g y).1.val H := congrArg Sigma.fst e
      have h := mem_insert_self (g x).1.val H
      rw [k] at h
      exact (mem_insert.mp h).resolve_right (t x)
    apply Fin.ext
    exact congrArg (fun c : Family n r => c.2.val) e
  refine ⟨⟨f,u⟩,fun y => ⟨(g y).1.val,mem_insert_self _ _,?_⟩⟩
  exact (erase_insert (t y)).symm

def route (r : ℕ) (H : Finset (Fin n)) (p : H ≠ univ) := Classical.choose (route_exists r H p)

def block (a b : Space r) (c : Family n r) : Set (Space d) :=
  {x | a ≠ 0 ∧ b ≠ 0 ∧ L.a x = a ∧ L.b x = b ∧
    ∃ h : mask (L.h x) ≠ univ, route r _ h (L.y x) = c}

theorem block_good (a b : Space r) (c : Family n r) {x} (h : x ∈ block L a b c) :
    Star L a b c.1 (block L a b c) := by
  refine ⟨h.1,h.2.1,?_,?_⟩
  · rintro z ⟨_,_,e,f,p,rfl⟩
    exact ⟨e,f,Classical.choose_spec (route_exists r _ p) (L.y z)⟩
  rintro y ⟨_,_,e,f,p,rfl⟩ z ⟨_,_,g,i,q,w⟩ m
  apply L.inj (e.trans g.symm) (f.trans i.symm) m
  have rw' : ∀ H K : Finset (Fin n), ∀ (p : H ≠ univ) (q : K ≠ univ), H = K →
      route r K q (L.y z) = route r H p (L.y y) → L.y y = L.y z := by
    rintro H K p q rfl v
    exact (route r H p).injective v.symm
  exact rw' _ _ p q m w

theorem block_base {o : Space d → ℕ} (u : Function.Injective o)
    (t : ∀ x y, level L x < level L y → o x < o y) (a b : Space r) (c : Family n r) :
    ∃ T, FreeBase (geom (Space d)) o T ∧ block L a b c ⊆ T := by
  apply enlarge u.injOn
  · intro x hx
    have g : L.a x ≠ 0 := hx.2.2.1.symm ▸ hx.1
    exact show x ≠ 0 from fun e => g (by rw [e,map_zero])
  intro D hd x hx low h
  obtain ⟨z,zD,zx⟩ : ∃ z ∈ D, z ≠ x := by
    by_contra! w
    exact hd.not_indep ((simple (hd.subset_ground hx) (hd.subset_ground hx)).subset (fun i e => Or.inl (w i e)))
  exact (block_good L a b c (h ⟨zD,zx⟩)).avoids t D hd x hx low h
