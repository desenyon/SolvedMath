module
public import N.Extend

@[expose] public section
noncomputable section
namespace Binary
open Set Module
open scoped Classical

abbrev Parts (r n : ℕ) := Fin r ⊕ Fin r ⊕ Fin n ⊕ Fin r

variable {d r n : ℕ} {B : Set (Space d)}

def mask (v : Space n) := Finset.univ.filter fun i => v i = 1

theorem mask_inj : Function.Injective (mask (n:=n)) := by
  intro v w h
  ext i
  have e : v i = 1 ↔ w i = 1 := by simpa [mask] using Finset.ext_iff.mp h i
  rcases two_values (v i) with a|a
  · exact a.trans ((two_values _).resolve_right (by simp [← e,a])).symm
  exact a.trans (e.mp a).symm

structure Frame (B : Set (Space d)) (r n : ℕ) where
  a : Space d →ₗ[F] Space r
  b : Space d →ₗ[F] Space r
  h : Space d →ₗ[F] Space n
  y : Space d → Space r
  inj : ∀ {x z}, a x = a z → b x = b z → mask (h x) = mask (h z) → y x = y z → x = z
  unit : ∀ x ∈ B, (a x = 0 ∨ b x = 0) ∧ (mask (h x)).card ≤ 1

def cut {I J : Type} (f : J → I) (e : Space d ≃ₗ[F] (I → F)) : Space d →ₗ[F] (J → F) where
  toFun x i := e x (f i)
  map_add' x z := by ext i; simp
  map_smul' c x := by ext i; simp

theorem makeFrame (p : (geom (Space d)).IsBase B) (q : d = r+r+n+r) :
    Nonempty (Frame B r n) := by
  have c : Fintype.card B = Fintype.card (Parts r n) := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,full_card p,dimension]
    simp [Parts,q,add_assoc]
  let j := Fintype.equivOfCardEq c
  let e := ((coords p).reindex j).equivFun
  let a := cut Sum.inl e
  let b := cut (fun i => Sum.inr (Sum.inl i)) e
  let h := cut (fun i => Sum.inr (Sum.inr (Sum.inl i))) e
  let y := cut (fun i => Sum.inr (Sum.inr (Sum.inr i))) e
  refine ⟨⟨a,b,h,y,?_,?_⟩⟩
  · intro x z A D H Y
    apply e.injective
    ext i
    rcases i with i|i|i|i
    · exact congrFun A i
    · exact congrFun D i
    · exact congrFun (mask_inj H) i
    · exact congrFun Y i
  intro x hx
  let u : B := ⟨x,hx⟩
  have t (i : Parts r n) : e x i = if j u = i then 1 else 0 := by
    have z : (coords p).reindex j (j u) = x := by simp [Basis.reindex_apply,coords,u]
    calc
      e x i = e ((coords p).reindex j (j u)) i := by rw [z]
      _ = _ := by simp [e,Basis.equivFun_apply,Finsupp.single_apply]
  constructor
  · rcases z : j u with k|k
    · right; ext i; simp [b,cut,t,z]
    · left; ext i; simp [a,cut,t,z]
  apply Finset.card_le_one.mpr
  intro i hi k hk
  simp [mask,h,cut,t] at hi hk
  simpa using hi.symm.trans hk

variable (L : Frame B r n)

def level (x : Space d) :=
  if x ∈ B then 0 else if L.a x = 0 ∨ L.b x = 0 then n+2 else n+1-(mask (L.h x)).card

theorem labels {V : Type} [Fintype V] (f : V → ℕ) :
    ∃ o : V → ℕ, Function.Injective o ∧ ∀ x y, f x < f y → o x < o y := by
  let u := Fintype.equivFin V
  let o := fun x => f x * Fintype.card V + (u x).val
  have t (x y) (h : f x < f y) : o x < o y := by
    have w := Nat.mul_le_mul_right (Fintype.card V) (show f x + 1 ≤ f y from h)
    rw [Nat.succ_mul] at w
    unfold o
    have := (u x).isLt
    omega
  refine ⟨o,?_,t⟩
  intro x y e
  have g : f x = f y := le_antisymm (le_of_not_gt fun h => (t y x h).ne e.symm)
    (le_of_not_gt fun h => (t x y h).ne e)
  apply u.injective
  apply Fin.ext
  unfold o at e
  rw [g] at e
  omega
