module
public import E.Count

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical
variable {F : Type} [Field F] (M : Mix F) {m n : ℕ} (A : Arr F n m)

def Mix.c := max (3/4 : ℝ) M.rho

theorem Mix.c_nn : 0 ≤ M.c := M.rho_nn.trans (le_max_right _ _)
theorem Mix.c_lt : M.c < 1 := max_lt (by norm_num) M.rho_lt

def move (i : Fin n) := M.b • feat A i

theorem move_inj : Injective (fun x : Row n (m+1) → F => M.b • x) := by
  intro x y h
  funext r
  exact mul_left_cancel₀ M.nz (congrFun h r)

theorem avoid_quad (odd : (2:F) ≠ 0) (G : Finset (Fin n)) {i j : Fin n}
    {r : Row n (m+2)} (h : block A r i j ≠ 0) (z : Row n (m+1) → F)
    (a : z ∈ G.image (move M A))
    (u : z + move M A i ∈ G.image (move M A))
    (v : z + move M A j ∈ G.image (move M A))
    (w : z + move M A i + move M A j ∈ G.image (move M A)) : False := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp a
  obtain ⟨u,_,hu⟩ := mem_image.mp u
  obtain ⟨v,_,hv⟩ := mem_image.mp v
  obtain ⟨w,_,hw⟩ := mem_image.mp w
  rw [← hu] at hw
  unfold move at hu hv hw
  rw [← smul_add] at hu hv hw
  exact no_quad odd A r h (move_inj M hu) (move_inj M hv) (move_inj M hw)

variable [Fintype F] (p : Fin n → Dist F)
theorem local_mass (hp : ∀ i, Allowed M (p i)) (G : Finset (Fin n))
    (d : m+1 < n) (h : ¬Bad A)
    (none : ∀ i ∈ G, ∀ j ∈ G, ∀ r, block A r i j = 0) :
    pr (joint p) (fun x => out A x ∈ G.image (move M A)) ≤ M.rho := by
  obtain ⟨j,s,nz,g⟩ := isolated A G d h none
  have t (x) (hx : out A x ∈ G.image (move M A)) : out A x s = 0 := by
    obtain ⟨i,hi,e⟩ := mem_image.mp hx
    rw [← e]
    simp [move,g i hi]
  apply one_fiber M p hp j
  intro x a b ha hb
  have k := congrFun (out_update A x j a (b-a)) s
  rw [add_sub_cancel,Pi.add_apply,Pi.smul_apply,smul_eq_mul,t _ hb,t _ ha,zero_add] at k
  exact (sub_eq_zero.mp ((mul_eq_zero.mp k.symm).resolve_right nz)).symm

theorem local_bound (odd : (2:F) ≠ 0) (hp : ∀ i, Allowed M (p i)) (d : m+1 < n)
    {e : ℝ} (he : 0 < e) (h : ¬Bad A) :
    (n:ℝ)^2 * mass (joint p) (out A) 0 ≤
      M.c * hits (feat A) + 3*e*(n:ℝ)^2 + 2*M.bound e*n := by
  let G := regular M p (out A) e
  let S := G.image (move M A)
  have st : Stable (joint p) (out A) S e := by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact smooth M p (out A) hp he hi M.mem _ (fun x a => out_update A x i a M.b)
  have w : hits (move M A) = hits (feat A) := by
    unfold hits move
    simp only [(move_inj M (m:=m) (n:=n)).eq_iff]
  have a : size (Fin n) = (n:ℝ) := by simp [size]
  rw [← w,← a]
  refine contract (p:=mass (joint p) (out A) 0) (move M A) G (many_regular M p (out A) he) he M.c_nn (pr_le _ _) ?_
  by_cases b : ∃ i ∈ G, ∃ j ∈ G, ∃ r, block A r i j ≠ 0
  · obtain ⟨i,hi,j,hj,r,t⟩ := b
    have x := st.pack he (u:=move M A i) (v:=move M A j) (mem_image_of_mem (move M A) hi)
      (mem_image_of_mem (move M A) hj) (avoid_quad M A odd G t)
    exact x.trans (le_max_left _ M.rho)
  push Not at b
  refine le_trans ?_ (le_max_right (3/4 : ℝ) M.rho)
  apply le_trans _ (local_mass M A p hp G d h b)
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (show e ≤ 3*e by linarith) _) (Nat.cast_nonneg S.card)) st.direct

theorem point_bound (odd : (2:F) ≠ 0) (hp : ∀ i, Allowed M (p i)) (d : m+1 < n)
    {e : ℝ} (he : 0 < e) :
    (n:ℝ)^2 * pr (joint p) (fun x => Bad (add x A)) ≤
      M.c * hits (feat A) + (1-M.c) * (n:ℝ)^2 * ind (Bad A)
        + 3*e*(n:ℝ)^2 + 2*M.bound e*n := by
  by_cases h : Bad A
  · have z (i : Fin n) : feat A i = 0 := (out_bad _ _).mpr (h.cons _)
    have w : hits (feat A) = (n:ℝ)^2 := by simp [hits,z,sq]
    rw [yes h,w]
    apply le_trans (mul_le_mul_of_nonneg_left (pr_le _ _) (sq_nonneg _))
    linarith [show 0 ≤ 3*e*(n:ℝ)^2 by positivity,show 0 ≤ (2:ℝ)*M.bound e*n by positivity]
  rw [no h,mul_zero,_root_.add_zero,pr_eq _ (fun x => (out_bad A x).symm)]
  exact local_bound M A p odd hp d he h
