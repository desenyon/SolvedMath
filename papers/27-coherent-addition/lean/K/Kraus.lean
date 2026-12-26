module
public import K.Rate
@[expose] public section
noncomputable section
namespace Shift
open QP Slice Matrix Finset
open scoped ComplexOrder
variable {n : ℕ}

abbrev Big (d n : ℕ) := Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ

def amp (H : Hom n) (d : ℕ) (X : Big d n) : Big d n :=
  of fun a b => H (of fun i j => X (a.1,i) (b.1,j)) a.2 b.2

def CP (H : Hom n) : Prop :=
  ∀ d : ℕ, ∀ X : Big d n, X.PosSemidef → (amp H d X).PosSemidef

theorem single_cp (B : Sq n) : CP (sand B) := by
  intro d X h
  let M : Big d n := of fun i j => if i.1 = j.1 then B i.2 j.2 else 0
  have he : amp (sand B) d X = M * X * Mᴴ := by
    ext ⟨a,i⟩ ⟨b,j⟩
    simp [amp,M,sand,mul_apply,Fintype.sum_prod_type,ite_mul,apply_ite]
  rw [he]
  exact h.mul_mul_conjTranspose_same _

theorem single_pos (B : Sq n) : Positive (sand B) := fun _ h => h.mul_mul_conjTranspose_same _

theorem mul_sand (H : Sq n) {s : ℝ} (hs : 0 ≤ s) :
    sand ((↑(Real.sqrt s) : ℂ) • H) = (s:ℂ) • sand H := by
  apply LinearMap.ext
  intro X
  simp [sand,smul_smul,Real.mul_self_sqrt hs]

theorem comp_sand (U H V : Sq n) :
    compMap (sand H) U V = sand (U*H*Vᴴ) := by
  apply LinearMap.ext
  intro X
  simp only [compMap,sand,LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,
    conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

def background (s : ℝ) (m : ℕ) :=
  compMap (corner 0 m) (diagonal (weight s m)) (diagonal (pre s m))

def kraus (s : ℝ) (m : ℕ) :=
  (↑(Real.sqrt s):ℂ) • (diagonal (weight s m)*diagonal (mask m)*(diagonal (pre s m))ᴴ)

theorem decomposition {s : ℝ} (hs : 0 < s) (m : ℕ) :
    extMap s m = background s m + sand (kraus s m) := by
  unfold extMap raw background kraus op
  rw [comp_add,comp_scale,comp_sand,mul_sand _ hs.le]

theorem preserved_background (s : ℝ) (m : ℕ) :
    Positive (background s m) ∧ Hered (background s m) :=
  ⟨pos_comp (corner_pos le_rfl _) _ _, hereditary (corner_good le_rfl _) _ _⟩

theorem violates {m : ℕ} (hm : 12 ≤ m) :
    phi (extMap (tune m) m) ≤ - (1 / (512 * (↑(4+m:ℕ):ℂ)^4)) ∧
    gamma (coeff (extMap (tune m) m)) < 0 := by
  have h := negative_rate hm
  constructor
  · rw [formula_phi]
    have h' : (rate m:ℂ) ≤ ((-(1 / (512 * ((4:ℝ)+m)^4)) : ℝ):ℂ) := by exact_mod_cast h
    push_cast at h' ⊢
    exact h'
  · have hneg : rate m < 0 := h.trans_lt (neg_neg_of_pos (by positivity))
    have hp : (0:ℂ) < ((4+m).factorial:ℂ) := by exact_mod_cast Nat.factorial_pos _
    have hn : phi (extMap (tune m) m) < 0 := by rw [formula_phi]; exact_mod_cast hneg
    rw [phi_gamma] at hn
    have hx := mul_neg_of_neg_of_pos hn hp
    rwa [div_mul_cancel₀ _ hp.ne'] at hx

theorem instability {n : ℕ} (hn : 16 ≤ n) :
    ∃ (H : Hom n) (B : Sq n), Positive H ∧ Hered H ∧
      CP (sand B) ∧ Positive (sand B) ∧ Hered (sand B) ∧
      bistochastic (H + sand B) ∧
      phi (H + sand B) ≤ - (1 / (512 * (n:ℂ)^4)) ∧
      gamma (coeff (H + sand B)) < 0 ∧ ¬ Hered (H + sand B) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 4+m := ⟨n-4, by omega⟩
  obtain ⟨hu,hg⟩ := violates (show 12 ≤ m by omega)
  refine ⟨background (tune m) m,kraus (tune m) m,(preserved_background _ _).1,
    (preserved_background _ _).2,single_cp _,single_pos _,sand_good _,?_⟩
  rw [←decomposition (tune_pos m)]
  exact ⟨normalized (tune_pos m) m,hu,hg,fun h => hg.not_ge (full h)⟩
end Shift
