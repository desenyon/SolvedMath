module
public import D.Law

@[expose] public section
noncomputable section
namespace Dyadic
open Finset
variable {n b q k : ℕ}

abbrev Sq (n : ℕ) := Matrix (Rows n) (Rows n) ℤ

def build (p : Box n) := complete p.1 p.2

def sample (n : ℕ) := univ.image (@build n)

theorem sign_inj : Function.Injective sign := by
  intro a b
  rcases two a with rfl|rfl <;> rcases two b with rfl|rfl <;> decide

theorem build_inj (n : ℕ) : Function.Injective (@build n) := by
  rintro ⟨A,x⟩ ⟨B,y⟩ e
  have g (i j : Rows n) := congrArg (fun P : Sq n => P i j) e
  apply Prod.ext
  · apply Matrix.ext
    intro i j
    apply sign_inj
    simpa [build,complete] using g i j.castSucc
  · funext i
    apply sign_inj
    simpa [build,complete] using g i (Fin.last n)

theorem sample_mem (X : Sq n) :
    X ∈ sample n ↔ ∀ i j, X i j = 1 ∨ X i j = -1 := by
  constructor
  · intro h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    intro i j
    unfold build complete
    rw [Matrix.of_apply,sign]
    split <;> simp
  intro g
  let f (i j : Rows n) : F := if X i j = 1 then 0 else 1
  have e (i j : Rows n) : sign (f i j) = X i j := by
    rcases g i j with a | a <;> simp [sign,f,a]
  let A : Rect n := Matrix.of fun i j => f i j.castSucc
  refine mem_image.mpr ⟨(A,fun i => f i (Fin.last n)),mem_univ _,?_⟩
  apply Matrix.ext
  intro i j
  induction j using Fin.lastCases
  · simp [build,complete,e]
  · simp [build,complete,A,e]

theorem sample_card (n : ℕ) : #(sample n) = 2^((n+1)^2) := by
  rw [sample,card_image_of_injective _ (build_inj n),card_univ,Fintype.card_prod,
    Fintype.card_congr (Matrix.of (m:=Rows n) (n:=Fin n) (α:=F)).symm,
    Fintype.card_fun,Fintype.card_fun,sizeV,sizeF,Fintype.card_fin]
  simp only [Rows,Fintype.card_fin,← pow_mul,← pow_add]
  ring_nf

theorem lattice (X : Sq n) (hX : X ∈ sample n) :
    ∃ y : ℤ, X.permanent = 2^h n * (base n + 2*y) := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hX
  exact ⟨noise p.1 p.2,affine p.1 p.2⟩

def event (q : ℕ) (a : ℤ) (X : Sq n) : Prop :=
  (2:ℤ)^(h n+1) * q ∣ X.permanent - 2^h n * (base n + 2*a)

instance eventDec (q : ℕ) (a : ℤ) (X : Sq n) : Decidable (event q a X) := by
  unfold event; infer_instance

theorem event_iff (p : Box n) (q : ℕ) (a : ℤ) :
    event q a (build p) ↔ (q:ℤ) ∣ noise p.1 p.2 - a := by
  have e : (build p).permanent = 2^h n * (base n + 2*noise p.1 p.2) := affine _ _
  rw [event,e,show (2:ℤ)^h n * (base n + 2*noise p.1 p.2) - 2^h n * (base n + 2*a) =
      2^(h n+1) * (noise p.1 p.2-a) by rw [pow_succ]; ring,
      Int.mul_dvd_mul_iff_left (by positivity)]

theorem distribution (hq : q=2^k) (hb : 0 < b) (hn : 32*b ≤ n) (a : ℤ) :
    |(q:ℝ) * #((sample n).filter (event q a)) - #(sample n)| ≤
      #(sample n) * bound n q b := by
  have e : (sample n).filter (event q a) =
      (univ.filter (fun p : Box n => (q:ℤ) ∣ noise p.1 p.2 - a)).image build := by
    ext X
    simp only [sample,mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨p,rfl⟩,g⟩
      exact ⟨p,(event_iff p q a).mp g,rfl⟩
    rintro ⟨p,g,rfl⟩
    exact ⟨⟨p,rfl⟩,(event_iff p q a).mpr g⟩
  rw [e,sample,card_image_of_injective _ (build_inj n),card_image_of_injective _ (build_inj n),
    card_univ]
  have g := law hq hb hn a
  unfold err at g
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,
    _root_.mul_one,_root_.mul_comm] at g
  exact g

open Finset Filter Topology

theorem bound_limit (q : ℕ → ℕ) (hq : ∀ n, 0 < q n)
    (hs : Tendsto (fun n : ℕ => (q n:ℝ)^2 / n) atTop (𝓝 0)) :
    Tendsto (fun n => bound n (q n) (n/32)) atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℕ => n/32) atTop atTop := by
    apply tendsto_atTop.mpr
    intro l
    filter_upwards [eventually_ge_atTop (32*l)] with n hn
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [Nat.mul_comm];exact hn)
  have r := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2)).comp t
  have u := (hs.const_mul 64).add (r.const_mul 4096)
  simp only [mul_zero,add_zero,Function.comp_def] at u
  refine squeeze_zero' ?_ ?_ u
  · filter_upwards [eventually_ge_atTop 32] with n hn
    unfold bound gap
    have h := gap_pos (hq n) (by omega : 0 < n/32)
    positivity
  filter_upwards [eventually_ge_atTop 32,(tendsto_order.mp hs).2 1 (by norm_num)]
    with n hn he
  have p : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have y : (0:ℝ) < q n := by exact_mod_cast hq n
  have l : (0:ℝ) < (n/32:ℕ) := by exact_mod_cast (by omega : 0<n/32)
  have v : (n:ℝ) ≤ 64*((n/32:ℕ):ℝ) := by exact_mod_cast (by omega : n ≤ 64*(n/32))
  unfold bound gap
  apply add_le_add
  · have g : rate (q n) (n/32) ≤ Real.exp (rate (q n) (n/32)) - 1 :=
      by linarith [Real.add_one_le_exp (rate (q n) (n/32))]
    have a : 0 < rate (q n) (n/32) := by unfold rate; positivity
    apply (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) a g).trans
    unfold rate
    field_simp
    nlinarith
  · have qn : (q n:ℝ) ≤ n := by
      have h1 : (1:ℝ) ≤ q n := by exact_mod_cast hq n
      have h2 : (q n:ℝ)^2 < 1*n := (div_lt_iff₀ p).mp he
      nlinarith
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right qn p.le,sq_le_sq₀ p.le (show 0 ≤ 64*((n/32:ℕ):ℝ) by positivity) |>.mpr v]

def rel (n q : ℕ) (a : ℤ) : ℝ :=
  (q:ℝ) * #((sample n).filter (event q a)) / #(sample n) - 1

theorem local_limit (q : ℕ → ℕ) (a : ℕ → ℤ) (k : ℕ → ℕ) (hq : ∀ n, q n = 2^k n)
    (hs : Tendsto (fun n : ℕ => (q n:ℝ)^2 / n) atTop (𝓝 0)) :
    Tendsto (fun n => rel n (q n) (a n)) atTop (𝓝 0) := by
  have u := bound_limit q (fun n => by rw [hq];positivity) hs
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ u
  filter_upwards [eventually_ge_atTop 32] with n hn
  have h : (0:ℝ) < #(sample n) := by rw [sample_card]; positivity
  rw [Real.norm_eq_abs,rel,div_sub_one h.ne',abs_div,abs_of_pos h,div_le_iff₀ h,_root_.mul_comm (bound _ _ _)]
  exact distribution (hq n) (by omega) (by omega) (a n)
