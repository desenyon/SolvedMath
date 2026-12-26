module
public import K.Deficit
@[expose] public section
noncomputable section
namespace Slice
open QP Matrix Finset
open scoped ComplexOrder
variable {m : ℕ}

def E (m : ℕ) := (proj (orig m))ᴴ
def embed (m : ℕ) (H : Map 6) := compMap H (E m) (E m)
def complete (m : ℕ) (H : Map 6) := embed m H + send (fill m H)
def recover (G : Map (m+6)) := compMap G (proj (orig m)) (proj (orig m))

@[simp] theorem E_aux (i : Fin m) (a : Fin 6) : E m (aux i) a = 0 := by
  simp [E,proj,(apart i a).symm]
@[simp] theorem E_orig (m : ℕ) (i a : Fin 6) :
    E m (orig m i) a = if a = i then 1 else 0 := by
  simp [E,proj,orig,(Fin.natAdd_injective 6 m).eq_iff]

@[simp] theorem e1 (H : Map 6) (a : Fin m) (b i j : Fin (m+6)) :
    coeff (embed m H) (aux a) b i j = 0 := by simp [embed,comp_coef,bars]
@[simp] theorem e2 (H : Map 6) (b : Fin m) (a i j : Fin (m+6)) :
    coeff (embed m H) a (aux b) i j = 0 := by simp [embed,comp_coef]
@[simp] theorem e3 (H : Map 6) (i : Fin m) (a b j : Fin (m+6)) :
    coeff (embed m H) a b (aux i) j = 0 := by simp [embed,comp_coef]
@[simp] theorem e4 (H : Map 6) (j : Fin m) (a b i : Fin (m+6)) :
    coeff (embed m H) a b i (aux j) = 0 := by simp [embed,comp_coef,bars]
@[simp] theorem e5 (H : Map 6) (m : ℕ) (a b i j : Fin 6) :
    coeff (embed m H) (orig m a) (orig m b) (orig m i) (orig m j) =
    coeff H a b i j := by
  simp [embed,comp_coef,bars]

theorem complete_entry (H : Map 6) (a b i j : Fin (m+6)) :
    coeff (complete m H) a b i j = coeff (embed m H) a b i j +
      if a = b ∧ i = j then fill m H i a else 0 := by
  rw [←send_entry]; rfl

theorem recover_complete (H : Map 6) (m : ℕ) : recover (m:=m) (complete m H) = H := by
  apply coeff_ext
  intro a b i j
  rw [recover,proj_entry,complete_entry,e5,fill_rr,ite_self,add_zero]

theorem complete_good {H : Map 6} (h : Fits H) (hm : 3 ≤ m) :
    Hered (complete m H) :=
  send_good (hereditary h.good _ _) (fill_nonneg h hm)

theorem complete_pos {H : Map 6} (h : Fits H) (hm : 3 ≤ m) :
    Positive (complete m H) := fun _ hx =>
  (pos_comp h.pos (E m) (E m) _ hx).add (send_pos (fill_nonneg h hm) _ hx)
end Slice
