import Frontiers.Correction
noncomputable section
namespace Four
open Stars Finset Ice
variable {E : Type} [DecidableEq E] [Fintype E]
abbrev Label := Fin 10
def spin (j : Label) : ℝ := if j.val = 0 then 1 else if j.val = 1 then -1 else 0
def bias (d : ℕ) (x y : ℝ) := 1 + (if d = 4 then 1/2 else 0) * x * y
def kernel2 (s : Finset E) (x : Signs E) (a : ℝ) := ∏ i ∈ s, (1 + sgn (x i) * a)
def major (s : Finset E) (x y : Signs E) : ℝ :=
  base s.card / 16 * av (fun a => av fun b =>
    bias s.card (spin a) (spin b) * (kernel2 s x (spin a) * kernel2 s y (spin b)))

lemma spin_av (f : ℝ → ℝ) :
    (av fun i => f (spin i)) = (8*f 0 + f 1 + f (-1))/10 := by
  norm_num [av,Fin.sum_univ_succ,spin]
  ring

lemma kernelCoeff (s t : Finset E) (h : t ⊆ s) (a : ℝ) :
    coeff (fun x => kernel2 s x a) t = a^t.card := by
  let f i b := (1 + sgn b * a) * (if i ∈ t then sgn b else 1)
  have e (x : Signs E) : kernel2 s x a * chi t x = ∏ i ∈ s, f i (x i) := by
    unfold f;rw [prod_mul_distrib,← prod_filter,
      show s.filter (· ∈ t) = t by ext i; simp;exact fun q => h q];rfl
  have b (i) : av (f i) = if i ∈ t then a else 1 := by
    by_cases q : i ∈ t <;> simp [q,av_bool,f,sgn] <;> ring
  unfold coeff;simp_rw [e,av_sub s f,b]
  rw [← prod_filter,show s.filter (· ∈ t) = t by ext i;simp;exact fun q => h q,prod_const]

def rawMoment (k : ℕ) : ℤ := 8 * (0:ℤ)^k + 1 + (-1:ℤ)^k
def pairMoment (d k l : ℕ) : ℤ :=
  (base d : ℤ) * (2 * rawMoment k * rawMoment l +
    (if d = 4 then 1 else 0) * rawMoment (k+1) * rawMoment (l+1))

lemma oneMoment (k : ℕ) : (av fun i => spin i ^ k) = (rawMoment k : ℝ) / 10 := by
  rw [spin_av (fun x => x^k)]
  simp [rawMoment]

lemma twoMoment (d k l : ℕ) :
    (base d : ℝ)/16 * (av fun a => av fun b =>
      bias d (spin a) (spin b) * (spin a ^ k * spin b ^ l)) =
    (pairMoment d k l : ℝ) / 3200 := by
  have h (a b) : bias d (spin a) (spin b) * (spin a ^ k * spin b ^ l) =
      spin a ^ k * spin b ^ l +
      ((if d = 4 then 1/2 else 0) * spin a ^ (k+1)) * spin b ^ (l+1) := by
    unfold bias;ring
  simp_rw [h,av_add,av_mul,av_rmul,av_mul,oneMoment]
  by_cases t : d = 4 <;> simp [pairMoment,t] <;> ring

lemma swapFour {A X : Type} [Fintype A] [Fintype X] (g : A → A → X → X → ℝ) :
    (av fun x => av fun y => av fun a => av fun b => g a b x y) =
      av fun a => av fun b => av fun x => av (g a b x) := by
  have h (x : X) := av_swap (fun y a => av fun b => g a b x y)
  simp_rw [h]
  rw [av_swap (fun x a => av fun y => av fun b => g a b x y)]
  apply Stars.cong; intro a
  have k (x : X) := av_swap (fun y b => g a b x y)
  simp_rw [k]
  exact av_swap (fun x b => av (g a b x))

lemma majorCoeff (s u v : Finset E) (hu : u ⊆ s) (hv : v ⊆ s) :
    pairCoeff (major s) u v = (pairMoment s.card u.card v.card : ℝ)/3200 := by
  rw [← twoMoment]
  let g (a b : Label) (x y : Signs E) := bias s.card (spin a) (spin b) *
    ((kernel2 s x (spin a) * chi u x) * (kernel2 s y (spin b) * chi v y))
  have e (x y : Signs E) : major s x y * (chi u x * chi v y) =
      (base s.card : ℝ)/16 * av (fun a => av fun b => g a b x y) := by
    unfold major
    rw [mul_assoc,← av_rmul]
    congr 1;apply Stars.cong;intro a;rw [← av_rmul]
    apply Stars.cong;intro b;unfold g;ring
  have b (a b : Label) : (av fun x => av (g a b x)) =
      bias s.card (spin a) (spin b) * (spin a ^ u.card * spin b ^ v.card) := by
    rw [← kernelCoeff s u hu,← kernelCoeff s v hv]
    unfold g coeff
    simp_rw [av_mul,av_rmul]
  unfold pairCoeff
  simp_rw [e,av_mul]
  congr 1
  rw [swapFour g]
  simp_rw [b]

omit [DecidableEq E] [Fintype E] in
lemma major_local (s : Finset E) (x y a b : Signs E) (hx : ∀ i ∈ s, x i = a i)
    (hy : ∀ i ∈ s, y i = b i) : major s x y = major s a b := by
  have p (t) : kernel2 s x t = kernel2 s a t := prod_congr rfl fun i hi => by rw [hx i hi]
  have q (t) : kernel2 s y t = kernel2 s b t := prod_congr rfl fun i hi => by rw [hy i hi]
  simp only [major,p,q]
end Four
