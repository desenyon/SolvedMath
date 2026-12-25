module
public import Weight.Threshold
@[expose] public section
noncomputable section
namespace Weight
open Finset
variable {V W : Type} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W] {d : ℕ}

def promote (e : V ↪ W) (i : Idx V d) : Idx W d :=
  ⟨i.val.map e, (mem_mons _).mpr (by rw [card_map]; exact (mem_mons _).mp i.property)⟩

theorem lift_poly (e : V ↪ W) {p : (V → Bool) → ℝ} (hp : p ∈ Poly V d) :
    (fun x : W → Bool => p (x ∘ e)) ∈ Poly W d := by
  obtain ⟨a,rfl⟩ := hp
  have h : (fun x : W → Bool => eval V d a (x ∘ e)) =
      ∑ i : Idx V d, a i • mon (i.val.map e) := by
    ext x
    simp [eval_apply,Finset.sum_apply,mon]
  rw [h]
  exact (Poly W d).sum_mem fun i _ => (Poly W d).smul_mem _ (mon_mem (by
    rw [card_map]
    exact (mem_mons _).mp i.property))

theorem restrict_iev (e : V ↪ W) (c : Idx W d → ℤ) (x : V → Bool) :
    iev (fun i : Idx V d => c (promote e i)) x =
      iev c (Function.extend e x (fun _ => false)) := by
  have hi : Function.Injective (promote (d:=d) e) := by
    intro i j h
    exact Subtype.ext (map_injective e (congrArg Subtype.val h))
  rw [iev,iev,eval_apply,eval_apply]
  apply Fintype.sum_of_injective _ hi
  · intro j hj
    have hn : ∃ v ∈ j.val, ¬ ∃ u, e u = v := by
      by_contra! h
      let t := univ.filter fun u => e u ∈ j.val
      have he : t.map e = j.val := by
        ext v
        rw [mem_map]
        constructor
        · rintro ⟨u,hu,rfl⟩
          exact (mem_filter.mp hu).2
        · intro hv
          obtain ⟨u,rfl⟩ := h v hv
          exact ⟨u,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
      have hc : t ∈ mons V d := by
        rw [mem_mons,← card_map (f:=e),he]
        exact (mem_mons _).mp j.property
      exact hj ⟨⟨t,hc⟩,Subtype.ext he⟩
    obtain ⟨v,hv,hn⟩ := hn
    apply mul_eq_zero_of_right
    apply prod_eq_zero hv
    rw [Function.extend_apply' _ _ _ hn]
    rfl
  · intro i
    simp [promote,mon,e.injective.extend_apply]

theorem Hard.pad {k : Kind} {L : ℝ} (H : Hard V d k L)
    (h : Fintype.card V ≤ Fintype.card W) : Hard W d k L := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  obtain ⟨f,p,hp,hr,hh⟩ := H
  refine ⟨fun x => f (x ∘ e),_,lift_poly e hp,?_,?_⟩
  · cases k <;> exact fun x => hr (x ∘ e)
  intro c hc
  let C := fun i : Idx V d => c (promote e i)
  let y := fun x : V → Bool => Function.extend e x (fun _ => false)
  have hy (x : V → Bool) : y x ∘ e = x := funext (fun u => e.injective.extend_apply x (fun _ => false) u)
  have he (x : V → Bool) : iev C x = iev c (y x) := restrict_iev _ _ _
  have hm : Reads k f (iev C) := by
    cases k <;> intro x <;> rw [he] <;> simpa only [hy] using hc (y x)
  obtain ⟨x,hx⟩ := hh C hm
  exact ⟨y x,by rwa [← he]⟩

end Weight
