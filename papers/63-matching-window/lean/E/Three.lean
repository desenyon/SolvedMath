module
public import E.Energy
public import E.Merge

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv
open scoped Classical
variable {F : Type} [Field F] {n m : ℕ}

def extra (A : Arr F n m) (a b c : Fin n) :=
  ∃ d, feat A a + feat A b = feat A c + feat A d

theorem block_rel (A : Arr F n m) (r : Row n (m+2)) {a b c d : Fin n}
    (h : feat A a + feat A b = feat A c + feat A d) (i : Fin n) :
    block A r i a + block A r i b = block A r i c + block A r i d := by
  unfold block
  by_cases u : ∃ j, i = r j
  · obtain ⟨j,rfl⟩ := u
    simp only [basis_hit _ r.injective]
    exact congrFun h (⟨cut j r,cut_inj r.injective j⟩ : Row n (m+1))
  simp only [basis_miss _ (show ∀ j, i ≠ r j from fun j hj => u ⟨j,hj⟩)]

theorem blocks_eq (odd : (2:F) ≠ 0) (A : Arr F n m) (r : Row n (m+2))
    {a b c d : Fin n} (h : feat A a + feat A b = feat A c + feat A d) :
    block A r a b = block A r c d := by
  have ha := block_rel A r h a
  have hb := block_rel A r h b
  have hc := block_rel A r h c
  have hd := block_rel A r h d
  rw [block_diag,zero_add] at ha
  rw [block_diag,_root_.add_zero,block_comm A r b a] at hb
  rw [block_diag,zero_add,block_comm A r c a,block_comm A r c b] at hc
  rw [block_diag,_root_.add_zero,block_comm A r d a,block_comm A r d b,block_comm A r d c] at hd
  apply mul_left_cancel₀ odd
  rw [two_mul,two_mul]
  exact (congrArg₂ (·+·) ha hb).trans ((by ring : _ = (block A r a c + block A r b c) +
    (block A r a d + block A r b d)).trans (congrArg₂ (·+·) hc hd))

def smaller {X : Type} (e : Perm (Fin (n+3))) (A : Arr X (n+3) m) : Arr X n m :=
  fun j i => A j (e i.succ.succ.succ)

theorem extra_delete (odd : (2:F) ≠ 0) (A : Arr F (n+3) m) (e : Perm (Fin (n+3)))
    (p : extra A (e 0) (e (Fin.succ 0)) (e (Fin.succ (Fin.succ 0)))) :
    Bad (smaller e A) := by
  intro r hr
  let t := fun i => e (r i).succ.succ.succ
  have ti : Injective t := e.injective.comp ((Fin.succ_injective _).comp
      ((Fin.succ_injective _).comp ((Fin.succ_injective _).comp hr)))
  have a (i) : e 0 ≠ t i := e.injective.ne (Fin.succ_ne_zero _).symm
  have b (i) : e (Fin.succ 0) ≠ t i :=
    e.injective.ne ((Fin.succ_injective _).ne (Fin.succ_ne_zero _).symm)
  let u := add (e (Fin.succ 0)) t
  have y (i) : e 0 ≠ u i := by
    cases i using Fin.cases
    · exact e.injective.ne (Fin.succ_ne_zero _).symm
    simp only [u,add_succ]; exact a _
  let z : Row (n+3) (m+2) := ⟨add (e 0) u,add_inj (add_inj ti b) y⟩
  have c (i) : e (Fin.succ (Fin.succ 0)) ≠ z i := by
    cases i using Fin.cases with
    | zero => exact e.injective.ne (Fin.succ_ne_zero _)
    | succ i =>
      change e _ ≠ add (e 0) u i.succ
      rw [add_succ]
      cases i using Fin.cases
      · exact e.injective.ne ((Fin.succ_injective _).ne (Fin.succ_ne_zero _))
      simp only [u,add_succ]
      exact e.injective.ne ((Fin.succ_injective _).ne
        ((Fin.succ_injective _).ne (Fin.succ_ne_zero _).symm))
  obtain ⟨d,h⟩ := p
  have f := blocks_eq odd A z h
  rw [block,block,basis_miss _ c] at f
  change minor (add _ (add _ A)) (add (e 0) u) = 0 at f
  rw [basis_head _ y,basis_head _ b] at f
  exact f

theorem triple_perm {i j k : Fin (n+3)} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    ∃ e : Perm (Fin (n+3)), e 0 = i ∧ e (Fin.succ 0) = j ∧
      e (Fin.succ (Fin.succ 0)) = k := by
  let t (x y z : Fin (n+3)) : Fin 3 → Fin (n+3) := add x (add y (fun _ => z))
  have inj {x y z} (u : x ≠ y) (v : x ≠ z) (w : y ≠ z) : Injective (t x y z) := by
    apply add_inj (add_inj (fun _ _ _ => Subsingleton.elim _ _) (fun _ => w))
    intro r
    cases r using Fin.cases
    · exact u
    rw [add_succ]; exact v
  obtain ⟨e,h⟩ := Perm.exists_extending_pair
    (t 0 (Fin.succ 0) (Fin.succ (Fin.succ 0))) (t i j k)
    (inj (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
      ((Fin.succ_injective _).ne (Fin.succ_ne_zero _).symm)) (inj a b c)
  exact ⟨e,h 0,by simpa only [t,add_succ,add_zero] using h (Fin.succ 0),
    by simpa only [t,add_succ,add_zero] using h (Fin.succ (Fin.succ 0))⟩
