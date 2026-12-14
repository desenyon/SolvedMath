import Frontiers.Radial
import Frontiers.Extremum
noncomputable section
namespace Four
open Finset Stars Ice
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
abbrev Signs (E : Type) := E → Bool
def blend (d y x : Signs E) (e : E) := if d e then x e else y e
def cross (t x y : Signs E) := blend t x y
def red (s : Finset E) (x : Signs E) : ℝ := ok s.card (ones s x)
def H (s : Finset E) (x y : Signs E) : ℝ :=
  4 * red s x * red s y +
  if s.card = 4 ∧ ones s (shift x y) = 4 then (-1:ℝ)^(ones s x) else 0
def dif (s : Finset E) (d : Signs E) := s.filter fun e => d e = true
def common (s : Finset E) (d : Signs E) := s.filter fun e => d e = false

lemma reindex (f : Signs E → Signs E → ℝ) :
    (av fun x => av (f x)) = av fun d => av fun y => av fun x =>
      f (blend d y x) (shift d (blend d y x)) := by
  have a : (av fun x => av (f x)) = av fun d => av fun x => f x (shift d x) := by
    rw [av_swap (fun d x => f x (shift d x))]
    refine Stars.cong fun x => ?_
    have h (d : Signs E) : shift d x = shift x d := by funext i; simp [shift,Bool.xor_comm]
    simp_rw [h]; exact (av_shift x (f x)).symm
  rw [a]
  apply Stars.cong;intro d
  let g (x : Signs E) := f x (shift d x)
  have b (y : Signs E) : (av fun x => g (blend d y x)) =
      av (fun x : Signs E => g (shift (fun e => d e && x e) y)) := by
    rw [← av_shift y (fun x => g (blend d y x))]
    apply Stars.cong;intro x
    congr 1;funext j
    cases a : d j <;> simp [blend,shift,a,Bool.xor_comm]
  change av g = av (fun y => av fun x => g (blend d y x))
  simp_rw [b]
  rw [av_swap (fun y (x : Signs E) => g (shift (fun e => d e && x e) y))]
  simp_rw [av_shift _ g,av_const]

omit [DecidableEq E] [Fintype E] in
lemma split (s : Finset E) (d y x : Signs E) :
    ones s (blend d y x) = ones (common s d) y + ones (dif s d) x := by
  have a := Host.split_card (s.filter fun e => blend d y x e = true) d
  unfold ones common dif
  have l : (s.filter fun e => blend d y x e = true).filter (fun e => d e = true) =
      (s.filter fun e => d e = true).filter (fun e => x e = true) := by
    rw [filter_filter,filter_filter];apply filter_congr;intro e _
    cases m : d e <;> simp [blend,m]
  have r : (s.filter fun e => blend d y x e = true).filter (fun e => d e = false) =
      (s.filter fun e => d e = false).filter (fun e => y e = true) := by
    rw [filter_filter,filter_filter];apply filter_congr;intro e _
    cases m : d e <;> simp [blend,m]
  rw [l,r,add_comm] at a;exact a.symm

omit [DecidableEq E] [Fintype E] in
lemma left (s : Finset E) (d y x : Signs E) :
    4 * red s (blend d y x) * red s (shift d (blend d y x)) =
    rad (dif s d) (before s.card (dif s d).card (ones (common s d) y)) x := by
  have e : shift d (blend d y x) = blend d y (fun i => !(x i)) := by
    funext i;cases h : d i <;> simp [shift,blend,h]
  have b : ones (dif s d) (fun i => !(x i)) = (dif s d).card - ones (dif s d) x := by
    have q := Host.split_card (dif s d) x
    simp only [ones,show ∀ b : Bool, ((!b) = true) = (b = false) by intro b;cases b <;> decide]
    omega
  simp only [red,e,split,b,rad,before,Int.cast_mul,Int.cast_ofNat]

omit [DecidableEq E] [Fintype E] in
lemma right (s : Finset E) (d y x : Signs E) :
    H s (blend d y x) (shift d (blend d y x)) =
    rad (dif s d) (after s.card (dif s d).card (ones (common s d) y)) x := by
  have h : shift (blend d y x) (shift d (blend d y x)) = d := by
    funext j; simp [shift,Bool.xor_comm,Bool.xor_left_comm,Bool.xor_assoc]
  unfold H
  rw [left,h,show ones s d = (dif s d).card from rfl]
  simp only [rad,after,Int.cast_add,Int.cast_ite,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_zero]
  split
  · rename_i h
    have a : (dif s d).card + (common s d).card = s.card := Host.split_card s d
    have z : (common s d).card = 0 := by omega
    rw [split s d y x,card_eq_zero.mp z];simp [ones]
  · ring

def correction (G : Host V E) (S : Finset E) (x y : Signs E) :=
  ∏ i, H (G.inc S i) (cross (endFlip G i) x y) (cross (endFlip G i) y x)

theorem conditioned (G : Host V E) (S : Finset E) (hd : ∀ i, (G.inc S i).card ≤ 5)
    (d y : Signs E) :
    (av fun x => ∏ i, 4 * red (G.inc S i) (blend d y x) *
      red (G.inc S i) (shift d (blend d y x))) ≤
    av (fun x => correction G S (blend d y x) (shift d (blend d y x))) := by
  let r i := dif (G.inc S i) d
  let u i := ones (common (G.inc S i) d) y
  have a (i) : (r i).card ≤ (G.inc S i).card := card_filter_le _ _
  have b (i) : u i ≤ (G.inc S i).card - (r i).card := by
    have e : (r i).card + (common (G.inc S i) d).card = (G.inc S i).card :=
      Host.split_card (G.inc S i) d
    have l : u i ≤ (common (G.inc S i) d).card := card_filter_le _ _
    omega
  let f i := rad (r i) (before (G.inc S i).card (r i).card (u i))
  let g i := rad (r i) (after (G.inc S i).card (r i).card (u i))
  have c (i) (s : Finset E) := actual _ _ (r i) s (hd i) (a i) (b i)
  have lt := switch_graph G f g (fun i s h => rad_out _ _ _ (fun hs =>
    h (hs.trans ((filter_subset _ _).trans (G.sub_inc (subset_univ S) i)))))
    (fun i s => (c i s).2) (fun i s => (c i s).1)
  have p (x t : Signs E) : cross t (blend d y x) (shift d (blend d y x)) =
      blend d y (shift t x) := by
    funext j; cases l : d j <;> cases m : t j <;> simp [cross,blend,shift,l,m]
  have q (x t : Signs E) : cross t (shift d (blend d y x)) (blend d y x) =
      shift d (blend d y (shift t x)) := by
    funext j; cases l : d j <;> cases m : t j <;> simp [cross,blend,shift,l,m]
  simp only [correction,p,q,left,right]
  exact lt
end Four
