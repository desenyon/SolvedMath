import Frontiers.Major
import Frontiers.Fifth
noncomputable section
namespace Four
open Finset Stars
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

lemma label_av (f : V → Label → ℝ) :
    (av fun x : V → Label => ∏ i, f i (x i)) = ∏ i, av (f i) := by
  simp only [av,← Fintype.prod_sum f,Fintype.card_fun,Nat.cast_pow,prod_div_distrib,
    prod_const,card_univ]

lemma double_av (f : V → Label → Label → ℝ) :
    (av fun a : V → Label => av fun b : V → Label => ∏ i, f i (a i) (b i)) =
    ∏ i, av (fun x => av (f i x)) := by
  have z (x : V → Label) := label_av (fun i => f i (x i))
  simp_rw [z]
  exact label_av (fun i x => av (f i x))

def K (x y : Label) := 1 + spin x * spin y
def Y (s : Finset V) (x : V → Label) (y : Label) := ∏ j ∈ s, K (x j) y
def L (s : Finset V) (i : V) (x : V → Label) :=
  av fun y => bias s.card (spin (x i)) (spin y) * Y s x y
def A (d : ℕ) : ℝ := base d / 16

variable (G : Host V E) (s : Finset E)
omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma deg (i : V) : (G.nb s i).card = (G.inc s i).card := by
  apply card_image_of_injOn
  intro e he f hf heq
  apply G.simple;rw [G.ends s i e he,G.ends s i f hf,heq]
omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma loop (i : V) : i ∉ G.nb s i := by
  intro h
  obtain ⟨e,he,r⟩ := mem_image.mp h
  rcases (mem_filter.mp he).2 with rfl|rfl <;> simp [Host.other,(G.loopless e).symm,G.loopless e] at r

def integrand (a b : V → Label) (x y : Signs E) :=
  ∏ i, bias (G.inc s i).card (spin (a i)) (spin (b i)) *
     (kernel2 (G.inc s i) (cross (endFlip G i) x y) (spin (a i)) *
      kernel2 (G.inc s i) (cross (endFlip G i) y x) (spin (b i)))

lemma exchange :
    crossed (endFlip G) (fun i => major (G.inc s i)) =
    (∏ i, A (G.inc s i).card) * av (fun a => av fun b =>
      av fun x => av (integrand G s a b x)) := by
  have q (x y : Signs E) :
      (∏ i, major (G.inc s i) (cross (endFlip G i) x y) (cross (endFlip G i) y x)) =
      (∏ i, A (G.inc s i).card) * av (fun a => av fun b => integrand G s a b x y) := by
    unfold major A integrand
    rw [prod_mul_distrib]
    congr 1
    exact (double_av (fun i a b => bias (G.inc s i).card (spin a) (spin b) *
      (kernel2 (G.inc s i) (cross (endFlip G i) x y) (spin a) *
      kernel2 (G.inc s i) (cross (endFlip G i) y x) (spin b)))).symm
  unfold crossed
  simp_rw [q,av_mul]
  rw [swapFour (integrand G s)]

lemma edge_av (a b : Label) :
    (av fun x => (1+sgn x*spin a)*(1+sgn x*spin b)) = K a b := by
  simp [av_bool,sgn,K];ring

lemma contract (a b : V → Label) :
    (av fun x => av (integrand G s a b x)) =
    ∏ i, bias (G.inc s i).card (spin (a i)) (spin (b i)) * Y (G.nb s i) a (b i) := by
  let f (u v : Label) (x : Bool) := (1+sgn x*spin u)*(1+sgn x*spin v)
  let p e := f (a (G.a e)) (b (G.b e))
  let q e := f (a (G.b e)) (b (G.a e))
  let c := ∏ i, bias (G.inc s i).card (spin (a i)) (spin (b i))
  have h (x y) : integrand G s a b x y =
      c * ((∏ e ∈ s, p e (x e)) * ∏ e ∈ s, q e (y e)) := by
    unfold integrand kernel2 c
    rw [prod_mul_distrib]
    congr 1
    simp_rw [← prod_mul_distrib]
    rw [G.incidence s (fun i e => (1+sgn (cross (endFlip G i) x y e)*spin (a i)) *
      (1+sgn (cross (endFlip G i) y x e)*spin (b i)))]
    apply prod_congr rfl; intro e _
    simp only [cross,blend,endFlip,decide_eq_true_eq,if_neg (G.loopless e),if_true,p,q,f]
    ring
  have l (x) : av (integrand G s a b x) =
      c * ((∏ e ∈ s, p e (x e)) * ∏ e ∈ s, av (q e)) := by
    rw [← av_sub s q,← av_mul,← av_mul]
    apply Stars.cong;intro y;exact h x y
  have w (i : V) : Y (G.nb s i) a (b i) =
      ∏ e ∈ G.inc s i, K (a (G.other i e)) (b i) := by
    unfold Y Host.nb
    apply prod_image;intro e he j hj z
    apply G.simple;rw [G.ends s i e he,G.ends s i j hj,z]
  simp_rw [l,av_mul,av_rmul,av_sub s p,w]
  rw [prod_mul_distrib,G.incidence s (fun i e => K (a (G.other i e)) (b i))]
  change c * _ = c * _
  congr 1
  rw [← prod_mul_distrib]
  apply prod_congr rfl;intro e _
  unfold p q f;rw [edge_av,edge_av]
  simp [Host.other,(G.loopless e).symm,mul_comm]

theorem transfer :
    crossed (endFlip G) (fun i => major (G.inc s i)) =
    (∏ i, A (G.inc s i).card) * av (fun x => ∏ i, L (G.nb s i) i x) := by
  rw [exchange];congr 1;apply Stars.cong;intro a
  simp_rw [contract,L,deg]
  exact label_av (fun i b => bias (G.inc s i).card (spin (a i)) (spin b) * Y (G.nb s i) a b)
end Four
