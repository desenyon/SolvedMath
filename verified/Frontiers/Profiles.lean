import Frontiers.Torus

noncomputable section
namespace Torus
open MeasureTheory AddCircle Finset Stars
variable {I V E C : Type} [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype C] [DecidableEq C]

def atom (i j : I) : ℕ := if j=i then 1 else 0
def unitZ (x : T) := fourier 1 x

lemma atom_eval (i : I) (z : I → T) : mono (atom i) z = unitZ (z i) := by
  unfold mono
  rw [prod_eq_single i]
  · simp [atom,unitZ]
  · intro j _ hn;rw [atom,if_neg hn,Nat.cast_zero,fourier_zero]
  · simp

omit [DecidableEq I] in
lemma mono_add (a b : I → ℕ) (z : I → T) :
    mono (fun i => a i + b i) z = mono a z * mono b z := by
  simp only [mono,Nat.cast_add,fourier_add,prod_mul_distrib]

variable (G : Host V E)
def tail (e : E) (x : Bool) := atom (if x then G.a e else G.b e)
def orientKernel (z : V → T) (e : E) := (unitZ (z (G.a e)) + unitZ (z (G.b e))) / 2
def orientIntegral := ∫ z : V → T, ∏ e, ‖orientKernel G z e‖

omit [Fintype V] [DecidableEq E] in
lemma tails (x : E → Bool) (i : V) : total (tail G) x i = Ice.outgoing G x i := by
  rw [Ice.tail_count];unfold total tail atom
  simp only [sum_boole,Nat.cast_id,eq_comm (a:=i)]

omit [Fintype E] [DecidableEq E] in
lemma tail_kernel (z : V → T) (e : E) : factor (tail G) z e = orientKernel G z e := by
  rw [factor,Fintype.sum_bool];simp [tail,atom_eval,orientKernel,add_comm]

theorem orientation_integral (h : Ice.evenDegrees G) : Ice.probability G ≤ orientIntegral G := by
  have m (x : E → Bool) : x ∈ Ice.orientations G ↔
      ∀ i, total (tail G) x i = Ice.degree G i / 2 := by
    simp only [Ice.orientations,mem_filter,mem_univ,true_and,forall_true_left,tails]
    exact forall_congr' fun i => by have := h i;omega
  have l := coefficient_bound (tail G) _ _ m
  simpa only [Ice.probability,Ice.EO,orientIntegral,tail_kernel,Fintype.card_bool,Nat.cast_ofNat] using l

def incColor (e : E) (c : C) (i : V × C) :=
  atom (G.a e,c) i + atom (G.b e,c) i
def freq (x : E → C) (i : V × C) := ((G.inc univ i.1).filter fun e => x e = i.2).card
def fiber (t : V × C → ℕ) :=
  (univ : Finset (E → C)).filter (fun x => ∀ i ∈ (univ : Finset (V × C)), freq G x i = t i)
def colorKernel (z : V × C → T) (e : E) :=
  (∑ c, unitZ (z (G.a e,c)) * unitZ (z (G.b e,c))) / Fintype.card C
def colorIntegral (C : Type) [Fintype C] := ∫ z : V × C → T, ∏ e, ‖colorKernel G z e‖

omit [Fintype C] [Fintype V] [DecidableEq E] in
lemma frequencies (x : E → C) (i : V × C) :
    total (incColor G) x i = freq G x i := by
  unfold total freq Host.inc
  rw [filter_filter,← Nat.cast_id ((univ.filter _).card),natCast_card_filter]
  apply sum_congr rfl
  intro e _
  obtain ⟨j,c⟩ := i
  have q := G.loopless e
  by_cases a : j = G.a e
  · subst j
    simp [incColor,atom,q,eq_comm (a:=c)]
  by_cases b : j = G.b e
  · subst j;simp [incColor,atom,q.symm,eq_comm (a:=c)]
  simp [incColor,atom,a,b]

omit [Fintype E] [DecidableEq E] in
lemma color_kernel (z : V × C → T) (e : E) : factor (incColor G) z e = colorKernel G z e := by
  unfold factor colorKernel
  congr 1;apply sum_congr rfl;intro c _
  exact (mono_add _ _ z).trans (by rw [atom_eval,atom_eval])

theorem profile_integral (t : V × C → ℕ) :
    ((fiber G t).card : ℝ)/(Fintype.card C : ℝ)^Fintype.card E ≤ colorIntegral G C := by
  have h (x : E → C) : x ∈ fiber G t ↔ ∀ i, total (incColor G) x i = t i := by
    simp [fiber,frequencies]
  simpa only [color_kernel,colorIntegral] using coefficient_bound (incColor G) _ _ h
end Torus
