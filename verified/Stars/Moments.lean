import Stars.Holder
import Stars.Cover
noncomputable section
namespace Stars
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def localF (s : Finset V) (x : V → Bool) : ℝ :=
  av fun b => ∏ i ∈ s, wt (x i) b

omit [Fintype V] [DecidableEq V] in
lemma local_pos (s : Finset V) (x : V → Bool) : 0 < localF s x :=
  av_pos fun _ => prod_pos fun _ _ => wt_pos ..

lemma triple {X : Type} [Fintype X] (f : X → ℝ) :
    av f ^ 3 = av (fun a => av fun b => av fun c => f a * f b * f c) := by
  simp only [av_mul, av_rmul]; ring

lemma shuffle {X : Type} [Fintype X] (F : X → Bool → Bool → Bool → ℝ) :
    (av fun x => av fun a => av fun b => av fun c => F x a b c) =
      (av fun a => av fun b => av fun c => av fun x => F x a b c) := by
  rw [av_swap]; apply cong; intro a
  rw [av_swap]; apply cong; intro b
  rw [av_swap]

lemma moment (s : Finset V) (h : s.card ≤ 3) :
    av (fun x => localF s x ^ 3) ≤ 272/243 := by
  have e : av (fun x => localF s x ^ 3) =
      av fun a => av fun b => av fun c =>
        (av fun d => wt d a * wt d b * wt d c)^s.card := by
    simp only [localF,triple]
    rw [shuffle]
    apply cong; intro a; apply cong; intro b; apply cong; intro c
    simp only [← prod_mul_distrib]
    rw [av_sub s (fun _ d => wt d a * wt d b * wt d c),prod_const]
  rw [e]
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 by omega) with h|h|h|h <;>
    norm_num [av_bool,wt,sgn,h]

omit [Fintype V] in
lemma local_flip (s : Finset V) (i : V) (hi : i ∉ s) (x : V → Bool) :
    localF s (flip i x) = localF s x := by
  apply cong; intro b
  apply prod_congr rfl; intro j hj
  have h : j ≠ i := by rintro rfl; contradiction
  simp [flip,shift,h]

end Stars
