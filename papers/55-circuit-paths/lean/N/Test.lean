module
public import N.Pack

@[expose] public section
noncomputable section
namespace Block
open Module Set Submodule
open scoped Classical

variable {n k d : ℕ} (L : Layout n k d) (e : E n ≃ E n)

def first (i : Fin n) := e (Sum.inl i)
def second (i : Fin n) := e (Sum.inr i)
def pos (p : Pair k) (b : Bool) := L.col (pick p b)
def marked (p : Pair k) (t : Tags d) := L.row (pick p t.1,t.2)
def rest (p : Pair k) := (first e) '' (range (marked L p))ᶜ
def trial (p : Pair k) := insert (second e (pos L p true))
  (insert (second e (pos L p false)) (rest L e p))

def Pass (a : Rows n × Rows n) := (mat a).Indep (range (first e)) ∧
  ∀ p, (mat a).Indep (trial L e p)

theorem coord (hn : 0 < n) {a : Rows n × Rows n} (h : Pass L e a) :
    ∃ c : Chart n, ∀ i, ∑ j, c i j • fill a (first e j) = fill a (second e i) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have inj : Function.Injective (first e) := e.injective.comp Sum.inl_injective
  have t := (linearIndepOn_range_iff inj (fill a)).mp (linear_iff.mp h.1)
  have g := t.span_eq_top_of_card_eq_finrank (by simp [V])
  have u (i : Fin n) : fill a (second e i) ∈ span F (range (fill a ∘ first e)) := by
    rw [g]; trivial
  exact Classical.axiomOfChoice fun i => (mem_span_range_iff_exists_fun F).mp (u i)

theorem separated {a : Rows n × Rows n} (h : Pass L e a) {c : Chart n}
    (z : ∀ i, ∑ j, c i j • fill a (first e j) = fill a (second e i)) : Safe L c := by
  intro p he
  let x := pos L p true
  let y := pos L p false
  let T := insert (second e y) (rest L e p)
  have xy : x ≠ y := fun u => by
    have := congrArg Prod.fst (L.col.injective u)
    exact (by decide : true ≠ false) this
  have xt : second e x ∉ T := by
    rintro (h'|⟨i,_,h'⟩)
    · exact xy (Sum.inr.inj (e.injective h'))
    exact Sum.inl_ne_inr (e.injective h')
  have hi : LinearIndepOn F (fill a) (insert (second e x) T) := linear_iff.mp (h.2 p)
  apply hi.notMem_span_of_insert xt
  have q : fill a (second e y) ∈ span F (fill a '' T) :=
    subset_span (mem_image_of_mem _ (mem_insert _ _))
  suffices v : fill a (second e x) - fill a (second e y) ∈ span F (fill a '' T) by
    simpa using (span F (fill a '' T)).add_mem v q
  rw [←z x,←z y,←Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro j _
  rw [←sub_smul]
  by_cases g : j ∈ range (marked L p)
  · obtain ⟨⟨s,i⟩,rfl⟩ := g
    have w := congrFun he (s,i)
    have r : c x (marked L p (s,i)) = c y (marked L p (s,i)) := by
      cases s
      · exact sub_eq_zero.mp w
      exact (sub_eq_zero.mp w).symm
    rw [r,sub_self,zero_smul]
    exact zero_mem _
  apply Submodule.smul_mem
  apply subset_span
  exact mem_image_of_mem _ (mem_insert_of_mem _ (show first e j ∈ rest L e p from
    mem_image_of_mem _ g))

theorem fill_inj : Function.Injective (@fill n) := by
  intro x y h
  exact Prod.ext (Subtype.ext (funext fun i => congrFun h (Sum.inl i)))
    (Subtype.ext (funext fun i => congrFun h (Sum.inr i)))

abbrev Out := (E n → E n) × Chart n × {a // Safe L a}

def records (a : Rows n × Rows n) (m : Out L) :=
  (∀ i, m.2.1 i = fill a (m.1 (Sum.inl i))) ∧
  (∀ i, ∑ j, m.2.2.val i j • m.2.1 j = fill a (m.1 (Sum.inr i))) ∧
  Function.Surjective m.1

theorem recovers {a b : Rows n × Rows n} {m : Out L}
    (x : records L a m) (y : records L b m) : a = b := by
  apply fill_inj
  funext i
  obtain ⟨j,rfl⟩ := x.2.2 i
  cases j with
  | inl j => exact (x.1 j).symm.trans (y.1 j)
  | inr j => exact (x.2.1 j).symm.trans (y.2.1 j)

theorem encode (hn : 0 < n) (h : ∀ a, ∃ e, Pass L e a) :
    Nat.card (Rows n × Rows n) ≤ Nat.card (Out L) := by
  have t (a) : ∃ m, records L a m := by
    obtain ⟨f,hf⟩ := h a
    obtain ⟨c,hc⟩ := coord L f hn hf
    exact ⟨(f,fill a ∘ first f,⟨c,separated L f hf hc⟩),fun _ => rfl,hc,f.surjective⟩
  choose p hp using t
  exact Nat.card_le_card_of_injective p (fun a b he => recovers L (hp a) (he.symm ▸ hp b))

theorem counting (hn : 0 < n) (h : ∀ a, ∃ e, Pass L e a) :
    2^((n-1)*n) * 2^((n-1)*n) ≤
    (2*n)^(2*n) * (2^(n*n) * (2^(n*n-k*k*(2*d)) * (2^(2*d)-1)^(k*k))) := by
  have lo := Nat.mul_le_mul (many hn) (many hn)
  rw [← Nat.card_prod] at lo
  have u := lo.trans (encode L hn h)
  have t := Nat.card_le_card_of_injective _ (inject L)
  rw [sizeCode] at t
  rw [Out,Nat.card_prod,Nat.card_prod,Nat.card_fun] at u
  have x : Nat.card (E n) = 2*n := by simp [E,two_mul]
  have y : Nat.card (Chart n) = 2^(n*n) := by simp [Chart,V,F,pow_mul]
  rw [x,y] at u
  exact u.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ t))
