import Mathlib.Data.Sym.Card
import Frontiers.Profiles
import Frontiers.Palette
import Frontiers.Transfer

/-! Encode vertex deficits by multisets of colors. Summing the Fourier
bound gives the actual count, with no assumption on the host graph. -/
noncomputable section
namespace Palette
open Finset Stars Torus
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (C : Type) [Fintype C] [DecidableEq C] (k : ℕ) (G : Host V E)

def slack (i : V) := k * Fintype.card C - (G.inc univ i).card
def deficit (x : E → C) (i : V) (c : C) := k - freq G x (i,c)

omit [DecidableEq E] [Fintype V] in
lemma freq_sum (x : E → C) (i : V) :
    (∑ c, freq G x (i,c)) = (G.inc univ i).card :=
  (card_eq_sum_card_fiberwise (s:=G.inc univ i) (t:=univ) (f:=x) (fun _ _ => mem_univ _)).symm

omit [DecidableEq E] in
lemma slack_sum (x : E → C) (h : valid C k G x) (i : V) :
    ∑ c, deficit C k G x i c = slack C k G i := by
  have b (c : C) (_ : c ∈ univ) : freq G x (i,c) ≤ k := h i (mem_univ _) c (mem_univ _)
  unfold deficit slack
  have z := sum_congr (s₁:=univ) rfl (fun c hc => Nat.sub_add_cancel (b c hc))
  rw [sum_add_distrib,freq_sum,sum_const,card_univ,smul_eq_mul,mul_comm (Fintype.card C)] at z
  omega

abbrev Record := ∀ i, Sym C (slack C k G i)
def decode (z : Record C k G) (ic : V × C) : ℕ :=
  k - Multiset.count ic.2 (z ic.1 : Multiset C)

omit [DecidableEq E] in
lemma record_exists (x : E → C) (h : valid C k G x) :
    ∃ z : Record C k G, ∀ ic, freq G x ic = decode C k G z ic := by
  let z (i : V) : Sym C (slack C k G i) :=
    ⟨∑ c, Multiset.replicate (deficit C k G x i c) c,by
      simp only [Multiset.card_sum,Multiset.card_replicate,slack_sum C k G x h]⟩
  refine ⟨z,?_⟩
  rintro ⟨i,c⟩
  have b : freq G x (i,c) ≤ k := h i (mem_univ _) c (mem_univ _)
  simp [decode,z,Multiset.count_sum',Multiset.count_replicate,deficit,Nat.sub_sub_self b]

def ways (i : V) := (Fintype.card C + slack C k G i - 1).choose (slack C k G i)

theorem count_integral [Nonempty C] :
    (count C k G : ℝ) ≤
      (∏ i, (ways C k G i : ℝ)) * (Torus.colorIntegral G C * (Fintype.card C : ℝ)^Fintype.card E) := by
  classical
  let S (z : Record C k G) := fiber G (decode C k G z)
  have a : univ.filter (valid C k G) ⊆ univ.biUnion S := by
    intro x hx
    obtain ⟨z,h⟩ := record_exists C k G x (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨z,mem_univ _,mem_filter.mpr ⟨mem_univ _,fun ic _ => h ic⟩⟩
  have b : (count C k G : ℝ) ≤ ∑ z, ((S z).card : ℝ) := by
    exact_mod_cast (card_le_card a).trans card_biUnion_le
  refine b.trans ((sum_le_sum (fun z _ => (div_le_iff₀
    (show (0:ℝ) < (Fintype.card C : ℝ)^Fintype.card E by positivity)).mp
    (profile_integral G (decode C k G z)))).trans_eq ?_)
  have sz : Fintype.card (Record C k G) = ∏ i, ways C k G i := by
    unfold Record ways
    rw [Fintype.card_pi]
    apply prod_congr rfl;intro i _;exact Sym.card_sym_eq_choose _
  rw [sum_const,card_univ,nsmul_eq_mul,sz,Nat.cast_prod]

def adjacent (i j : V) : ℝ := if i ∈ G.nb univ j then 1 else 0

omit [DecidableEq E] in
theorem incidence_graph (x : E → C) (h : valid C k G x) :
    let A := adjacent G
    let δ := fun i c => (deficit C k G x i c : ℝ)
    let s := fun i => (slack C k G i : ℝ)
    (∑ i, ∑ j, A i j * ∑ c, ((k:ℝ)-δ i c)*δ j c) =
      k*((k * (Fintype.card C:ℝ))*(∑ j, s j) - ∑ j, s j^2) -
        ∑ i, ∑ j, A i j * ∑ c, δ i c * δ j c := by
  apply incidence
  · intro i;exact_mod_cast slack_sum C k G x h i
  intro j
  have sz : (G.nb univ j).card = (G.inc univ j).card := Four.deg G univ j
  rw [slack, Nat.cast_sub (degree_cap C k G x h j), Nat.cast_mul,sub_sub_cancel]
  simp [adjacent,sum_boole,sz]
end Palette
