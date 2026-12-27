module
public import K.Mult
@[expose] public section
namespace Orbit
open Matrix MvPolynomial

def ascending : ℕ → Tape → Bool
| _,[] => true
| k,x::xs => decide (k ≤ key x.1) && ascending (key x.1+1) xs

def fac : ℕ → ℕ
| 0 => 1
| n+1 => (n+1)*fac n
def scale (e : E) : G := (fac e.1 * fac e.2.1 * fac e.2.2.1 * fac e.2.2.2,0)
def amt (x : Item) := times (times (scale x.1) x.2.2) x.2.1
def acc : Tape → G
| [] => zed
| x::xs => plus (amt x) (acc xs)


theorem asc_lower {k : ℕ} {l : Tape} (h : ascending k l = true) (x : Item) (hx : x ∈ l) :
    k ≤ key x.1 := by
  induction l generalizing k with
  | nil => simp at hx
  | cons a l ih =>
    rw [ascending,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl|g
    · exact h.1
    · exact le_trans (Nat.le_succ_of_le h.1) (ih h.2 g)

theorem strict_asc {k : ℕ} {l : Tape} (h : ascending k l = true) :
    l.Pairwise (fun a b => key a.1 < key b.1) := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    rw [ascending,Bool.and_eq_true] at h
    exact List.pairwise_cons.mpr ⟨asc_lower h.2,ih h.2⟩

theorem asc_inj {l : Tape} (h : ascending 0 l = true) :
    Set.InjOn (fun i => ex (l.get i).1) (↑(Finset.univ : Finset (Fin l.length))) := by
  intro i _ j _ e
  have eq := congrArg key (ex_inj e)
  have h' := List.pairwise_iff_get.mp (strict_asc h)
  exact le_antisymm (le_of_not_gt fun g => (h' j i g).ne eq.symm)
    (le_of_not_gt fun g => (h' i j g).ne eq)

theorem fac_fac (n : ℕ) : fac n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fac,ih,Nat.factorial_succ]

theorem scale_val (e : E) : val (scale e) = weight (ex e) := by
  simp [val,scale,fac_fac,weight,Fin.prod_univ_four,ex0,ex1,ex2,ex3]

theorem acc_val (l : Tape) :
    val (acc l) = (l.map (fun x => weight (ex x.1) * val x.2.2 * val x.2.1)).sum := by
  induction l with
  | nil => simp [acc]
  | cons a l ih => simp [acc,ih,amt,scale_val]

theorem result_per (n : ℕ) (f : Fin n → Form) {a : G}
    (h : (fun l => (ascending 0 l,acc l)) (build n f) = (true,a)) :
    (paired (fun i => look true (f i)) (fun i => look false (f i))).permanent = val a := by
  let l := build n f
  have hl : ascending 0 l = true := congrArg Prod.fst h
  have ha : acc l = a := congrArg Prod.snd h
  rw [←ha,acc_val,map_sum]
  exact paired_diag _ _ _ _ _ (build_sum false n f (show l = build n f from rfl))
    _ (build_sum true n f rfl) (asc_inj hl)

end Orbit
