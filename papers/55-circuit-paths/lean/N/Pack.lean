module
public import N.Base

@[expose] public section
noncomputable section
namespace Block
open Set
open scoped Classical

abbrev Pair (k : ℕ) := Fin k × Fin k
abbrev Tags (k : ℕ) := Bool × Fin k
abbrev Cells (k d : ℕ) := Pair k × Tags d
abbrev W (d : ℕ) := {f : Tags d → F // f ≠ 0}

structure Layout (n k d : ℕ) where
  col : Tags k ↪ Fin n
  row : Tags k × Fin d ↪ Fin n

variable {n k d : ℕ} (L : Layout n k d)

def pick (p : Pair k) (s : Bool) : Tags k :=
  (s, if s then p.1 else p.2)

def addr (x : Cells k d) : Pair n :=
  (L.col (pick x.1 (!x.2.1)), L.row (pick x.1 x.2.1,x.2.2))

def self (x : Cells k d) : Pair n :=
  (L.col (pick x.1 x.2.1), L.row (pick x.1 x.2.1,x.2.2))

theorem unique_addr : Function.Injective (addr L) := by
  rintro ⟨⟨i,j⟩,s,r⟩ ⟨⟨a,b⟩,t,u⟩ e
  have g := L.row.injective (congrArg Prod.snd e)
  have h := L.col.injective (congrArg Prod.fst e)
  cases s <;> cases t <;> simp [pick] at g h ⊢ <;> grind

theorem off (x : Cells k d) : self L x ∉ range (addr L) := by
  rintro ⟨y,e⟩
  have g := congrArg (fun t => t.1.1) (L.row.injective (congrArg Prod.snd e))
  have h := congrArg Prod.fst (L.col.injective (congrArg Prod.fst e))
  change y.2.1 = x.2.1 at g
  change (!y.2.1) = x.2.1 at h
  simp [g] at h

def get (a : Chart n) (p : Pair n) := a p.1 p.2
def diff (a : Chart n) (p : Pair k) (t : Tags d) : F :=
  get a (addr L (p,t)) - get a (self L (p,t))
def Safe (a : Chart n) : Prop := ∀ p, diff L a p ≠ 0

abbrev Extra := (range (addr L))ᶜ
abbrev Code := (Extra L → F) × (Pair k → W d)
def pack (a : {a // Safe L a}) : Code L :=
  (fun i => get a.val i.val,fun p => ⟨diff L a.val p,a.property p⟩)

theorem inject : Function.Injective (pack L) := by
  rintro ⟨a,h⟩ ⟨b,g⟩ e
  have u (i : Pair n) (t : i ∉ range (addr L)) : get a i = get b i :=
    congrFun (congrArg Prod.fst e) ⟨i,t⟩
  have v (p : Pair k) (t : Tags d) : diff L a p t = diff L b p t :=
    congrFun (congrArg Subtype.val (congrFun (congrArg Prod.snd e) p)) t
  apply Subtype.ext
  ext i j
  change get a (i,j) = get b (i,j)
  by_cases w : (i,j) ∈ range (addr L)
  · obtain ⟨⟨p,t⟩,he⟩ := w
    rw [←he]
    have z := v p t
    unfold diff at z
    rw [u _ (off L _)] at z
    exact sub_left_inj.mp z
  exact u _ w

theorem sizeCode :
    Nat.card (Code L) = 2^(n*n-k*k*(2*d)) * (2^(2*d)-1)^(k*k) := by
  have h : Nat.card (Extra L) = n*n-k*k*(2*d) := by
    rw [Extra,Nat.card_coe_set_eq,ncard_compl,ncard_range_of_injective (unique_addr L)]
    simp [Pair,Cells,Tags]
  have g : Nat.card (W d) = 2^(2*d)-1 := by
    change Nat.card (↑({0}ᶜ : Set (Tags d → F))) = _
    rw [Nat.card_coe_set_eq,ncard_compl,ncard_singleton]
    simp [Tags,F]
  rw [Code,Nat.card_prod,Nat.card_fun,Nat.card_fun,g,h]
  simp [F,Pair]
