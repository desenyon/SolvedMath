import Stars.Equality
import Stars.Witness
noncomputable section
namespace Stars
open Finset
lemma possible7 : 194 ∈ attainable 7 :=
  ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,seven,Fintype.card_fin _,count7⟩
lemma possible8 : 450 ∈ attainable 8 :=
  ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,eight,Fintype.card_fin _,count8⟩

lemma residue (n : ℕ) (hn : 23 ≤ n) :
    ∃ k r x : ℕ, n = r + 6*k ∧ x ∈ attainable r ∧ 23 * 102^r < 100 * x^6 := by
  have z : 1 ∈ attainable 0 := by simpa using example_graph 0
  have h15 := combine possible7 possible8
  have h16 := combine possible8 possible8
  have h23 := combine possible7 h16
  rcases (show n%6=0 ∨ n%6=1 ∨ n%6=2 ∨ n%6=3 ∨ n%6=4 ∨ n%6=5 by omega) with h|h|h|h|h|h
  · exact ⟨n/6,0,1,by omega,z,by decide⟩
  · exact ⟨(n-7)/6,7,194,by omega,possible7,by decide⟩
  · exact ⟨(n-8)/6,8,450,by omega,possible8,by decide⟩
  · exact ⟨(n-15)/6,15,194*450,by omega,h15,by decide⟩
  · exact ⟨(n-16)/6,16,450*450,by omega,h16,by decide⟩
  · exact ⟨(n-23)/6,23,194*(450*450),by omega,h23,by decide⟩

lemma uniform_lower (n : ℕ) (hn : 23 ≤ n) :
    (102:ℝ)^n * (23/100) < (M n:ℝ)^6 := by
  obtain ⟨k,r,x,rfl,hx,b⟩ := residue n hn
  have cmp : x * 102^k ≤ M (r + 6*k) :=
    le_csSup (bounded _) (combine hx ((exact_multiple k) ▸ maximum_attained (6*k)))
  have c := Nat.mul_lt_mul_of_pos_right b (by positivity : 0 < 102^(6*k))
  have w : 23 * 102^(r+6*k) < 100 * (M (r+6*k))^6 := by
    rw [pow_add,← mul_assoc]
    refine c.trans_le ?_
    rw [mul_assoc,Nat.mul_comm 6 k, pow_mul,← mul_pow,Nat.mul_comm k 6]
    exact Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left cmp _)
  have e : (23:ℝ) * 102^(r+6*k) < 100 * (M (r+6*k):ℝ)^6 := by exact_mod_cast w
  linarith

lemma decay500 : decay^500 < 23/100 := by
  have h : decay^50 ≤ (861:ℝ)/1000 := by norm_num [decay]
  rw [show 500=50*10 by rfl,pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg decay_pos.le _) h 10).trans_lt (by norm_num)

namespace Host
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Host V E)
theorem few_exceptions (size : 23 ≤ Fintype.card V) (maximal : G.count = M (Fintype.card V)) :
    G.exceptions.card < 500 := by
  by_contra! h
  have b := G.stability
  rw [maximal] at b
  have p := (pow_le_pow_of_le_one decay_pos.le decay_lt.le h).trans_lt decay500
  exact (not_lt_of_ge b) ((mul_lt_mul_of_pos_left p (by positivity : (0:ℝ) < 102^Fintype.card V)).trans
    (uniform_lower _ size))

theorem has_block (size : 500 ≤ Fintype.card V) (maximal : G.count = M (Fintype.card V)) :
    ∃ A B, cell (G.nb univ) A B := by
  classical
  have h := G.few_exceptions (by omega) maximal
  obtain ⟨i,_,m⟩ := exists_mem_not_mem_of_card_lt_card
    (show G.exceptions.card < (univ : Finset V).card by rw [card_univ];omega)
  simp [exceptions] at m
  obtain ⟨A,B,_,r⟩ := m
  exact ⟨A,B,r⟩
end Host

theorem recurrence (n : ℕ) (h : 494 ≤ n) : M (n+6) = 102*M n := by
  apply le_antisymm _ (attach_block n)
  obtain ⟨V,E,hV,dV,hE,dE,G,sz,q⟩ := maximum_attained (n+6)
  obtain ⟨A,B,t⟩ := G.has_block (by omega) (by rw [sz,q])
  have order : Fintype.card (Host.Rest (A ∪ B)) = n := by have := G.order_rest t;omega
  rw [← q,G.remove_block t]
  have r : (G.rest (A ∪ B)).count ∈ attainable n :=
    ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,_,order,rfl⟩
  exact Nat.mul_le_mul_left _ (le_csSup (bounded _) r)

namespace Host
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Host V E)
theorem extremizers (n : ℕ) (h : 494 ≤ n) (sz : Fintype.card V = n+6) :
    G.count = M (n+6) ↔ ∃ A B, cell (G.nb univ) A B ∧ (G.rest (A ∪ B)).count = M n := by
  constructor
  · intro p
    obtain ⟨A,B,c⟩ := G.has_block (by omega) (by rw [sz,p])
    refine ⟨A,B,c,?_⟩
    rw [G.remove_block c,recurrence n h] at p
    omega
  · rintro ⟨A,B,c,m⟩
    rw [G.remove_block c,m,recurrence n h]
end Host
end Stars
