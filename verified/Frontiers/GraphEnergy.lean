import Frontiers.Eliminate

noncomputable section
namespace Ice
open Stars Matrix Real Finset
variable {V E C : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Host V E)

def twist (σ : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => (if i = j then diagCost (D G i) else 0) - σ i j * Palette.adjacent G i j

omit [Fintype V] in
lemma untwisted : twist G (fun _ _ => 1) = pinnedGraph G := by
  ext i j;simp [twist,pinnedGraph]

lemma graph_pair (σ : V → V → ℝ) (sy : Symm (Matrix.of σ)) (un : ∀ i j, |σ i j| = 1) :
    Pair (pinnedGraph G) (twist G σ) univ := by
  have t (i j) : σ i j = σ j i := sy i j
  constructor
  · intro i j;by_cases e : i=j
    · simp [e]
    simp [pinnedGraph,e,Ne.symm e,adj_sym G i j]
  · intro i j;by_cases e : i=j
    · simp [e]
    simp [twist,e,Ne.symm e,adj_sym G i j,t i j]
  · intro i _;simp [pinnedGraph,twist,Palette.adjacent,Four.loop]
  intro i _ j _ ne
  simp only [twist,pinnedGraph,of_apply,if_neg ne,zero_sub,abs_neg,abs_mul,un,
    one_mul,neg_neg,Palette.adjacent];split <;> norm_num

lemma directed (f : V → E → ℝ) :
    (∑ i, ∑ e ∈ G.inc univ i, f i e) = ∑ e, (f (G.a e) e + f (G.b e) e) := by
  simp only [Host.inc,sum_filter]
  rw [sum_comm];apply sum_congr rfl;intro e _
  have p (i : V) :
      (if i = G.a e ∨ i = G.b e then f i e else 0) =
      (if i = G.a e then f i e else 0) + (if i = G.b e then f i e else 0) := by
    by_cases h : i = G.a e
    · simp [h,G.loopless e]
    simp [h]
  simp_rw [p]
  rw [sum_add_distrib,Fintype.sum_ite_eq',Fintype.sum_ite_eq']

lemma to_incident (i : V) (f : V → ℝ) :
    (∑ j, Palette.adjacent G i j * f j) =
      ∑ e ∈ G.inc univ i, f (G.other i e) := by
  simp_rw [adj_sym G i]
  simp only [Palette.adjacent,ite_mul,one_mul,zero_mul,← sum_filter]
  rw [show univ.filter (fun j => j ∈ G.nb univ i) = G.nb univ i by ext;simp,
    Host.nb,sum_image]
  intro e he b hb h
  apply G.simple;rw [G.ends univ i _ he,G.ends univ i _ hb,h]

lemma graph_quad (σ : V → V → ℝ) (sy : ∀ i j, σ i j = σ j i) (un : ∀ i j, |σ i j| = 1)
    (x : V → ℝ) :
    quad univ (twist G σ) x =
      (∑ i, (x i)^2 / D G i) +
      ∑ e, (x (G.a e) - σ (G.a e) (G.b e) * x (G.b e))^2 := by
  let f i j := x i^2 - σ i j * x i * x j
  have r (i) : (∑ j, twist G σ i j * x i * x j) =
      x i^2 / D G i + ∑ e ∈ G.inc univ i, f i (G.other i e) := by
    have a := to_incident G i (fun j => σ i j*x i*x j)
    simp only [twist,of_apply,sub_mul,sum_sub_distrib,ite_mul,zero_mul,Fintype.sum_ite_eq,f,
      sum_const,nsmul_eq_mul]
    rw [← a]
    have b : (∑ j, σ i j * Palette.adjacent G i j * x i * x j) =
        ∑ j, Palette.adjacent G i j * (σ i j*x i*x j) := by
      apply sum_congr rfl;intros;ring
    rw [b];unfold diagCost D degree;ring
  unfold quad
  simp_rw [r]
  rw [sum_add_distrib,directed G (fun i e => f i (G.other i e))]
  congr 1
  apply sum_congr rfl;intro e _
  simp only [Host.other,if_true,if_neg (G.loopless e).symm,f,sy (G.b e) (G.a e)]
  have t : σ (G.a e) (G.b e) ^ 2 = 1 := by rw [← sq_abs,un,one_pow]
  rw [sub_sq,mul_pow,t];ring

def gap (s : ℝ) (x y : ℂ) := (x.re-y.re)^2 + (x.im-s*y.im)^2
lemma gap_one (x y : ℂ) : gap 1 x y = ‖x-y‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply];simp [gap,sq]

lemma graph_plane (σ : V → V → ℝ) (sy : ∀ i j, σ i j = σ j i) (un : ∀ i j, |σ i j| = 1)
    (x : V → ℂ) :
    plane univ (pinnedGraph G) (twist G σ) x =
      (∑ i, ‖x i‖^2 / D G i) +
      ∑ e, gap (σ (G.a e) (G.b e)) (x (G.a e)) (x (G.b e)) := by
  unfold plane
  rw [← untwisted,graph_quad G (fun _ _ => 1) (by intros;rfl) (by intros;simp),
    graph_quad G σ sy un]
  simp only [gap,one_mul,Complex.sq_norm,Complex.normSq_apply,add_div,sum_add_distrib,← sq]
  ring

variable [Fintype C]
lemma graph_energy {X : Type} (U : C → X → ℂ) (K : ℝ) (uk : ∀ y, ∑ c, ‖U c y‖^2 = K)
    (σ : V → V → ℝ) (sy : ∀ i j, σ i j = σ j i) (un : ∀ i j, |σ i j| = 1)
    (x : V → X) :
    energy U univ (pinnedGraph G) (twist G σ) x =
      (∑ i, K / D G i) +
      ∑ e, ∑ c, gap (σ (G.a e) (G.b e)) (U c (x (G.a e))) (U c (x (G.b e))) := by
  unfold energy
  simp_rw [graph_plane G σ sy un]
  rw [sum_add_distrib,sum_comm,sum_comm (s:=univ (α:=C)) (t:=univ (α:=E))]
  simp_rw [← sum_div,uk]
end Ice
