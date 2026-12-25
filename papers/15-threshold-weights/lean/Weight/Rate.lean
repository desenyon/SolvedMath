module

public import Weight.Design

@[expose] public section
noncomputable section
namespace Weight
open Finset
variable {G I : Type} [DecidableEq G] {k : G → ℕ} {d h : ℕ}

def mirror (d h : ℕ) : Freq d h ≃ Freq d h where
  toFun a i := (a i)ᶜ
  invFun a i := (a i)ᶜ
  left_inv a := by ext i; simp
  right_inv a := by ext i; simp

theorem mirror_mass (a : Freq d h) :
    mass a + mass (mirror d h a) = d*h := by
  unfold mass
  rw [← sum_add_distrib]
  have hp (i : Fin d) : (a i).card + ((mirror d h a) i).card = h := by
    change _ + (a i)ᶜ.card = h
    rw [card_compl,Fintype.card_fin,Nat.add_sub_of_le (by simpa using card_le_univ (a i))]
  simp [hp]

def rate (d h : ℕ) : ℝ :=
  (((2:ℝ)^h)^d * d * (h - (2:ℝ)) - d) * Real.log 2

def score (d : ℕ) (l : List (Mode k)) := Real.log (l.map (gain d)).prod

theorem prod_pos (d : ℕ) (l : List (Mode k)) : 0 < (l.map (gain d)).prod := by
  apply List.prod_pos
  intro a ha
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
  exact gain_pos _ _

theorem score_cons (d : ℕ) (p : Mode k) (l : List (Mode k)) :
    score d (p::l) = Real.log (gain d p) + score d l := by
  rw [score, List.map_cons,List.prod_cons,Real.log_mul (gain_pos d p).ne' (prod_pos d l).ne']
  rfl

theorem score_append (d : ℕ) (l m : List (Mode k)) :
    score d (l++m) = score d l + score d m := by
  simp only [score,List.map_append,List.prod_append, Real.log_mul (prod_pos d l).ne' (prod_pos d m).ne']

theorem line_score (C : Stage k d h) {l : List (Freq d h)}
    (hall : ∀ a, a ∈ l) (hn : l.Nodup) : score d (C.line l) = rate d h := by
  let f (a : Freq d h) : ℝ := (mass a - (d:ℝ)) * Real.log 2
  have hp (m : List (Freq d h)) :
      score d (m.flatMap fun x => [C.a.pack x,C.b.pack x]) = 2 * (m.map f).sum := by
    induction m with
    | nil => simp [score]
    | cons x m ih =>
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,score_cons,
        Block.log_gain,ih,List.map_cons,List.sum_cons]
      unfold f
      ring
  have hl : l.toFinset = univ := by ext; simp [hall]
  have he : ∑ a, f a = ∑ a, f (mirror d h a) :=
    (Fintype.sum_equiv (mirror d h) _ f (fun _ => rfl)).symm
  have hf (a : Freq d h) : f a + f (mirror d h a) = (d:ℝ) * (h - (2:ℝ)) * Real.log 2 := by
    have h0 : (mass a:ℝ) + mass (mirror d h a) = d * (h:ℝ) := by exact_mod_cast mirror_mass a
    unfold f
    rw [← add_mul]
    congr 1
    linarith
  rw [Stage.line,score_cons,hp,Block.log_gain,← List.sum_toFinset _ hn,hl,two_mul]
  conv_lhs => rhs; rhs; rw [he]
  rw [← sum_add_distrib]
  unfold f at hf ⊢
  simp only [hf,sum_const,card_univ,nsmul_eq_mul,rate]
  have hc : Fintype.card (Freq d h) = (2^h)^d := by simp [Freq,Fintype.card_finset]
  rw [hc]
  simp [mass]
  ring

theorem design_amplifies [Fintype G] [Fintype I] [Nonempty I]
    {C : I → Stage k d h} {r : I → ℕ} (H : Design C r) :
    Amplifies (Poly (Slot k) d) (Fintype.card (Idx (Slot k) d))
      (Real.exp ((Fintype.card I:ℝ) * rate d h)) := by
  classical
  obtain ⟨l,hl,hlp⟩ := sorted_exists (mass (d:=d) (h:=h))
  obtain ⟨m,hm,hmp⟩ := sorted_exists r
  have hnl : l.Nodup := hlp.imp (fun h => h.1)
  have he (n : List I) : score d (Design.seq C l n) = (n.length:ℝ) * rate d h := by
    induction n with
    | nil => simp [score,Design.seq]
    | cons i n ih =>
      change score d ((C i).line l ++ Design.seq C l n) = _
      rw [score_append,ih,line_score _ hl hnl,List.length_cons,Nat.cast_add,Nat.cast_one]
      ring
  have hlen : m.length = Fintype.card I := by
    rw [← List.toFinset_card_of_nodup (show m.Nodup from hmp.imp (fun h => h.1)),
      show m.toFinset = univ by ext; simp [hm],card_univ]
  rw [← hlen,← he,score,Real.exp_log (prod_pos _ _)]
  apply path_interpolation (H.good hlp hmp) _ (Design.saturated hl m)
  obtain ⟨i⟩ := ‹Nonempty I›
  exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨i,hm i,show (C i).w.pack (fun _ => ∅) ∈
    (C i).line l from List.mem_cons_self⟩)

end Weight
