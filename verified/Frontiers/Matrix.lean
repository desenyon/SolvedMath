import Frontiers.Regular
/-! A cyclic matrix on a saturated component. Its distinguished row
can be given either majority without changing any other row. -/
noncomputable section
namespace Four
open Finset Stars
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]

def matrix (u : B5) (p : Bool) (a b : B5) : Bool :=
  decide (b = a ∨ b = a+1 ∨ (a = u ∧ p = true ∧ b = a+2))

theorem rows : ∀ u p a, (univ.filter (fun b => matrix u p a b = true)).card =
    if a = u ∧ p = true then 3 else 2 := by decide +kernel
theorem cols : ∀ u p b, (univ.filter (fun a => matrix u p a b = true)).card =
    if b = u+2 ∧ p = true then 3 else 2 := by decide +kernel

def index5 (S : Finset V) (h : S.card = 5) (i : V) : B5 :=
  if t : i ∈ S then Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans h) ⟨i,t⟩ else 0

omit [Fintype V] in
lemma inject5 (S : Finset V) (h : S.card = 5) :
    Set.InjOn (index5 S h) (↑S : Set V) := by
  intro i hi j hj
  simp [index5,show i ∈ S from hi,show j ∈ S from hj]

def reds (s : Finset E) (x : E → Bool) := (s.filter (fun e => x e = true)).card

omit [Fintype V] [DecidableEq E] in
lemma line (G : Host V E) (s : Finset E) (i : V) (S : Finset V) (h : S.card = 5)
    (d : G.nb s i = S) (x : E → Bool) (f : B5 → Bool)
    (hx : ∀ e ∈ G.inc s i, x e = f (index5 S h (G.other i e))) :
    reds (G.inc s i) x = (univ.filter fun a => f a = true).card := by
  let z := fun e => index5 S h (G.other i e)
  have inj : Set.InjOn z ↑(G.inc s i) := by
    intro e he b hb eq
    have u := inject5 S h (show G.other i e ∈ S by rw [← d];exact mem_image_of_mem _ he)
      (show G.other i b ∈ S by rw [← d];exact mem_image_of_mem _ hb) eq
    apply G.simple;rw [G.ends s i e he,G.ends s i b hb,u]
  have full : (G.inc s i).image z = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn inj,← deg,d,h];simp [B5]
  unfold reds
  rw [← full,filter_image,card_image_of_injOn (inj.mono (filter_subset _ _))]
  congr 1
  apply filter_congr; intro e he;rw [hx e he]

variable (G : Host V E) (s : Finset E)
omit [DecidableEq E] in
lemma repaint (d : ∀ i, (G.inc s i).card = 5)
    (u v : V) (ne : v ≠ u) (na : v ∉ G.nb s u)
    (cov : Four.covered (G.nb s) u) (x : E → Bool) (good : G.valid4 s x) :
    ∃ y, G.valid4 s y ∧ reds (G.inc s u) y ≠ reds (G.inc s v) y := by
  obtain ⟨A,B,ua,ca,cb,dis,ab,ba⟩ := cov
  let a := index5 A ca
  let b := index5 B cb
  let p := decide (v ∈ A ∨ reds (G.inc s v) x = 2)
  let f (i j : V) := if i ∈ A then matrix (a u) p (a i) (b j)
                    else matrix (a u) p (a j) (b i)
  let y (e : E) := if G.a e ∈ A ∪ B then f (G.a e) (G.b e) else x e
  have pair (i j : V) (hai : i ∈ A) (hbj : j ∈ B) :
      f i j = matrix (a u) p (a i) (b j) ∧ f j i = matrix (a u) p (a i) (b j) := by
    simp [f,hai,disjoint_left.mp dis.symm hbj]
  have row (i : V) (hi : i ∈ A) : reds (G.inc s i) y =
      if i = u ∧ p = true then 3 else 2 := by
    have h : a i = a u ↔ i = u := ⟨fun k => inject5 A ca hi ua k,fun k => by rw [k]⟩
    rw [line G s i B cb (ab i hi) y (matrix (a u) p (a i)) ?_,rows]
    · simp only [h]
    intro e he
    have hm : G.other i e ∈ B := by rw [← ab i hi];exact mem_image_of_mem _ he
    have r := pair i (G.other i e) hi hm
    rcases (mem_filter.mp he).2 with rfl|rfl
    · simp [Host.other] at r
      simpa [y,hi,Host.other,b] using r.1
    · simp [Host.other,(G.loopless e).symm] at r hm
      simpa [y,hm,Host.other,(G.loopless e).symm,b] using r.2
  have col (i : V) (hi : i ∈ B) : reds (G.inc s i) y =
      if b i = a u + 2 ∧ p = true then 3 else 2 := by
    rw [line G s i A ca (ba i hi) y (fun t => matrix (a u) p t (b i)) ?_,cols]
    intro e he
    have hm : G.other i e ∈ A := by rw [← ba i hi];exact mem_image_of_mem _ he
    have r := pair (G.other i e) i hm hi
    rcases (mem_filter.mp he).2 with rfl|rfl
    · simp [Host.other] at r
      simpa [y,hi,Host.other,a] using r.2
    · simp [Host.other,(G.loopless e).symm] at r hm
      simpa [y,hm,Host.other,(G.loopless e).symm,a] using r.1
  have outside (i : V) (hi : i ∉ A ∪ B) :
      reds (G.inc s i) y = reds (G.inc s i) x := by
    unfold reds;congr 1;apply filter_congr;intro e he
    have h : G.a e ∉ A ∪ B := by
      intro t
      have z : i ∈ G.nb s (G.a e) ∨ i = G.a e := by
        rcases (mem_filter.mp he).2 with rfl|rfl
        · exact Or.inr rfl
        exact Or.inl (mem_image.mpr ⟨e,mem_filter.mpr ⟨(mem_filter.mp he).1,Or.inl rfl⟩,
          by simp [Host.other]⟩)
      apply hi
      rcases z with z|rfl
      · rcases mem_union.mp t with t|t
        · rw [ab _ t] at z;exact mem_union_right _ z
        rw [ba _ t] at z;exact mem_union_left _ z
      exact t
    rw [show y e = x e from if_neg h]
  have old (i : V) : reds (G.inc s i) x = 2 ∨ reds (G.inc s i) x = 3 := by
    have h := good i (mem_univ _)
    have k := Host.split_card (G.inc s i) x
    rw [d] at k;unfold Host.good4 at h;unfold reds;omega
  refine ⟨y,?_,?_⟩
  · intro i _
    have bnd : reds (G.inc s i) y = 2 ∨ reds (G.inc s i) y = 3 := by
      by_cases h : i ∈ A ∪ B
      · rcases mem_union.mp h with h|h
        · rw [row _ h];split <;> simp
        rw [col _ h];split <;> simp
      rw [outside i h];exact old i
    have k := Host.split_card (G.inc s i) y
    rw [d] at k;unfold reds at bnd;unfold Host.good4;omega
  rw [row _ ua]
  by_cases va : v ∈ A
  · rw [row _ va];simp [p,va,ne]
  rw [ab _ ua] at na
  rw [outside v (by simp [va,na])]
  rcases old v with h|h <;> simp [p,va,h]
end Four
