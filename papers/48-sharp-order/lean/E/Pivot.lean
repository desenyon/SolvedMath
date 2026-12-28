module
public import E.Polar

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] {n : ℕ}

def unitV (F : Type) [Field F] (i : Fin n) : V F n := Pi.single i 1

def Hollow (B : Form F n) := ∀ i, B (unitV F i) (unitV F i) = 0

theorem bilHollow (A : Arr F (n+2) n) : Hollow (bil A) := by
  intro i
  rw [bil,laplace]
  apply sum_eq_zero
  intro j _
  by_cases h : j=i
  · subst j
    rw [laplace]
    apply mul_eq_zero_of_right
    exact sum_eq_zero fun k _ => by rw [add_succ,add_zero]; simp [unitV,cut]
  simp [unitV,h]

def Pivot (B : Form F n) (i j : V F n) :=
  ∀ v w, B i j * B v w = B i v * B j w + B i w * B j v

def Low (B : Form F n) :=
  ∀ i j, B (unitV F i) (unitV F j) ≠ 0 → Pivot B (unitV F i) (unitV F j)

theorem pivot_unique {B : Form F n} (h : Polar B)
    {i j v w : V F n} (hi : B i i=0) (hj : B j j=0) (hp : B i j ≠ 0)
    (he : B i j * B v w ≠ B i v * B j w + B i w * B j v)
    (a b c : F)
    (k : ∀ u, a * B u i + b * B u j + c * B u w = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ki := k i
  have kj := k j
  have kv := k v
  rw [hi,mul_zero,zero_add] at ki
  rw [hj,h.sym j i,mul_zero,_root_.add_zero] at kj
  rw [h.sym v i,h.sym v j] at kv
  have e : c * (B i j * B v w - (B i v * B j w + B i w * B j v)) = 0 := by
    linear_combination B i j * kv - B i v * kj - B j v * ki
  have ec := (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr he)
  simp only [ec,zero_mul,_root_.add_zero,mul_eq_zero,hp,or_false] at ki kj
  exact ⟨kj,ki,ec⟩

variable [Fintype F]
theorem av_unique {X : Type} [Fintype X] [Nonempty X] (P : X → Prop)
    (h : ∀ i j, P i → P j → i=j) :
    av (fun a => ind (P a)) ≤ 1 / size X := by
  rw [av_count]
  apply div_le_div_of_nonneg_right _ (size_pos _).le
  exact_mod_cast (card_le_one (s:=univ.filter P)).mpr
    (fun a ha b hb => h _ _ (mem_filter.mp ha).2 (mem_filter.mp hb).2)

theorem pivot_kernel {B : Form F n} (h : Polar B) (hd : Hollow B) (hh : ¬Low B) :
    av (fun x => ind (NullAt B x)) ≤ 1/(size F)^3 := by
  unfold Low Pivot at hh
  push Not at hh
  obtain ⟨r,s,hp,v,w,he⟩ := hh
  let i := unitV F r
  let j := unitV F s
  let d (t : F × F × F) := t.1 • i + t.2.1 • j + t.2.2 • w
  have eq (t : F × F × F) : av (fun x => ind (NullAt B x)) =
      av (fun x => ind (NullAt B (x + d t))) :=
    av_via (Equiv.addRight (d t)) (fun x => ind (NullAt B x))
  rw [← av_const (X:=F × F × F) (av (fun x => ind (NullAt B x))),av_eq eq,av_swap]
  apply av_bound
  intro x
  have e : size (F × F × F) = size F ^ 3 := by
    simp only [size,Fintype.card_prod,Nat.cast_mul]
    ring
  rw [← e]
  apply av_unique
  rintro ⟨a,b,c⟩ ⟨u,l,g⟩ ha hb
  have k (y : V F n) :
      (a-u)*B y i + (b-l)*B y j + (c-g)*B y w = 0 := by
    have H := ha y
    have G := hb y
    simp only [d,h.plus,h.smul] at H G
    linear_combination H - G
  obtain ⟨e1,e2,e3⟩ := pivot_unique h (hd r) (hd s) hp he _ _ _ k
  rw [sub_eq_zero] at e1 e2 e3
  rw [e1,e2,e3]

theorem pivot_gain (odd : (2:F) ≠ 0) {B : Form F n} (h : Polar B) (hd : Hollow B)
    (hh : ¬Low B) :
    av (fun x => score (B x x)) ≤ 3/(4*size F) := by
  have e := (quadratic_bias odd h (fun x => B x x) h.change).trans (pivot_kernel h hd hh)
  have t : 1 / size F ^ 3 ≤ (3 / (4 * size F)) ^ 2 := by
    have p := size_pos F
    field_simp
    linarith [size_ge F]
  have p := size_pos F
  nlinarith [e.trans t,show 0 < 3 / (4 * size F) by positivity]
