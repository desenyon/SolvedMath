module
public import D.Extension
public import D.Dyadic

@[expose] public section
noncomputable section
namespace Dyadic
open Equiv Finset
open scoped Classical
variable {n b : ℕ}
def sign (x : F) : ℤ := if x = 1 then -1 else 1

def complete (A : Rect n) (x : V (Rows n)) : Matrix (Rows n) (Rows n) ℤ :=
  Matrix.of fun i j => sign (Fin.lastCases (motive:=fun _ => F) (x i) (A i) j)

def boards (A : Rect n) (i : Rows n) :=
  univ.filter fun R => Fits A (univ.erase i) univ R

theorem boards_mem {A : Rect n} {i : Rows n} {R : Marks n} :
    R ∈ boards A i ↔ Fits A (univ.erase i) univ R := by simp [boards]

def pos (σ : Perm (Rows n)) (j : Fin n) := (σ j.castSucc,j)

theorem pos_inj (σ : Perm (Rows n)) : Function.Injective (pos σ) :=
  fun _ _ e => congrArg Prod.snd e

theorem subset_sum (A : Rect n) (σ : Perm (Rows n)) (i : Rows n)
    (hi : σ (Fin.last n) = i) :
    (∏ j : Fin n, sign (A (σ j.castSucc) j)) =
    ∑ R ∈ boards A i with σ ∈ extenders R, (-2:ℤ)^#R := by
  let S := univ.filter fun j : Fin n => A (σ j.castSucc) j = 1
  have eq : (∏ j : Fin n, sign (A (σ j.castSucc) j)) = ∏ _j ∈ S, (1 + (-2:ℤ)) := by
    unfold S sign
    rw [prod_filter]
    rfl
  rw [eq,prod_one_add]
  refine sum_bij (fun s _ => s.image (pos σ)) ?_ ?_ ?_ ?_
  · intro s hs
    have m := mem_powerset.mp hs
    apply mem_filter.mpr
    constructor
    · apply boards_mem.mpr
      constructor
      · intro p hp
        obtain ⟨j,g,rfl⟩ := mem_image.mp hp
        exact ⟨mem_erase.mpr ⟨fun e => Fin.castSucc_ne_last j
          (σ.injective (e.trans hi.symm)),mem_univ _⟩,mem_univ _,(mem_filter.mp (m g)).2⟩
      · intro p hp q hq e
        obtain ⟨a,_,rfl⟩ := mem_image.mp hp
        obtain ⟨b,_,rfl⟩ := mem_image.mp hq
        exact congrArg (pos σ) (Fin.castSucc_inj.mp (σ.injective e))
      · intro p hp q hq e
        obtain ⟨a,_,rfl⟩ := mem_image.mp hp
        obtain ⟨b,_,rfl⟩ := mem_image.mp hq
        exact congrArg (pos σ) e
    · apply in_ext.mpr
      intro p hp
      obtain ⟨j,_,rfl⟩ := mem_image.mp hp
      rfl
  · exact fun _ _ _ _ e => image_injective (pos_inj σ) e
  · intro R h
    obtain ⟨a,b⟩ := mem_filter.mp h
    have g := boards_mem.mp a
    have z := in_ext.mp b
    refine ⟨R.image Prod.snd,mem_powerset.mpr ?_,?_⟩
    · intro j hj
      obtain ⟨p,m,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_univ _,by rw [z _ m]; exact (g.allow _ m).2.2⟩
    rw [image_image]
    convert image_id (s:=R) using 1
    exact image_congr fun p hp => Prod.ext (z p hp) rfl
  · intro s _
    rw [prod_const,card_image_of_injective _ (pos_inj σ)]

def cofac (A : Rect n) (i : Rows n) : ℤ :=
  ∑ l ∈ range (n+1), coef n l * #(pool A (univ.erase i) univ l)

theorem cofac_sum (A : Rect n) (i : Rows n) :
    2^h n * cofac A i =
    ∑ σ : Perm (Rows n) with σ (Fin.last n)=i, ∏ j : Fin n, sign (A (σ j.castSucc) j) := by
  have e :
      (∑ σ : Perm (Rows n) with σ (Fin.last n)=i, ∏ j : Fin n, sign (A (σ j.castSucc) j)) =
      ∑ R ∈ boards A i, (-2:ℤ)^#R * (n-#R).factorial := by
    rw [sum_congr rfl (fun σ hs => subset_sum A σ i (mem_filter.mp hs).2)]
    simp_rw [sum_filter (fun R => _ ∈ extenders R) (fun R => (-2:ℤ)^#R)]
    rw [sum_comm]
    apply sum_congr rfl
    intro R m
    have v : ((univ.filter (fun σ : Perm (Rows n) => σ (Fin.last n) = i)).filter fun σ => σ ∈ extenders R)
        = pinned i R := by ext; simp [pinned,and_comm]
    rw [← sum_filter,v,sum_const,pin_card (boards_mem.mp m),nsmul_eq_mul,_root_.mul_comm]
  have bound : ∀ R ∈ boards A i, #R ∈ range (n+1) := by
    intro R m
    have r := (boards_mem.mp m).bound
    simpa using Nat.lt_succ_of_le r
  rw [e,← sum_fiberwise_of_maps_to (g:=Finset.card) bound,cofac,mul_sum]
  apply sum_congr rfl
  intro l hl
  rw [← _root_.mul_assoc,coef_factor (Nat.le_of_lt_succ (mem_range.mp hl))]
  have eq : (boards A i).filter (fun R => #R=l) = pool A (univ.erase i) univ l := by
    ext
    simp only [mem_filter,boards_mem,in_pool]
  rw [eq,sum_congr rfl (g:=fun _ => (-2:ℤ)^l * (n-l).factorial)
    (fun R h => by rw [(in_pool.mp h).2]),sum_const,nsmul_eq_mul,_root_.mul_comm]

theorem expand (A : Rect n) (x : V (Rows n)) :
    (complete A x).permanent = 2^h n * ∑ i, cofac A i * sign (x i) := by
  rw [Matrix.permanent,← sum_fiberwise univ (fun σ : Perm (Rows n) => σ (Fin.last n)),mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← _root_.mul_assoc,cofac_sum,sum_mul]
  apply sum_congr rfl
  intro σ hσ
  rw [Fin.prod_univ_castSucc]
  simp [complete,Matrix.of_apply,(mem_filter.mp hσ).2]

theorem cofac_parity (A : Rect n) (i : Rows n) :
    (cofac A i : F) = blend A n (bit n) i := by
  simp only [cofac,Int.cast_sum,Int.cast_mul,Int.cast_natCast,blend,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,bit,omitV,parity]

theorem odd_bound (hb : 32*b ≤ n) :
    2^b * count (fun A : Rect n => #(univ.filter fun i => (cofac A i : F) ≠ 0) ≤ b) ≤
      n * Fintype.card (Rect n) := by
  have g := leading_bound (I:=Rows n) (J:=Fin n) (bit_lead n)
    (b:=b) (by simp [Rows];omega) (by simpa) (by simp [Rows])
    (by simpa [Rows] using (half n).trans (Nat.le_succ n)) (by simpa using half n)
  apply le_trans _ (g.trans (Nat.mul_le_mul_right _ (half n)))
  apply Nat.mul_le_mul_left
  apply count_le
  intro A hA
  simpa only [wt,cofac_parity] using hA
