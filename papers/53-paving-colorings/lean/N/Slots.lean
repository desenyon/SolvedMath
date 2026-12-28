module
public import N.Small

@[expose] public section
noncomputable section
namespace Joint
open Set
open scoped Classical
variable {α : Type} [Finite α] {S T : Set α} {k r : ℕ}

theorem assign (hk : 0 < k) (hr : 0 < r) (s : S.ncard ≤ k*r) (t : T.ncard ≤ k*r) :
    ∃ f : α → Grid k r, InjOn f S ∧ InjOn f T := by
  let : Nonempty (Grid k r) := ⟨⟨⟨0,hk⟩,⟨0,hr⟩⟩⟩
  obtain ⟨f,_,i⟩ := (toFinite S).exists_injOn_of_encard_le (t := (univ : Set (Grid k r)))
    (by
      rw [← (toFinite S).cast_ncard_eq,← (toFinite _).cast_ncard_eq,ncard_univ]
      rw [Nat.card_prod,Nat.card_fin,Nat.card_fin]; exact_mod_cast s)
  have q : (T \ S).ncard ≤ (f '' (S ∩ T))ᶜ.ncard := by
    rw [ncard_compl,(i.mono inter_subset_left).ncard_image,Nat.card_prod,Nat.card_fin,Nat.card_fin,
      show T \ S = T \ (S ∩ T) by ext; simp,ncard_sdiff inter_subset_right]
    omega
  obtain ⟨g,a,j⟩ := (toFinite (T \ S)).exists_injOn_of_encard_le (t := (f '' (S ∩ T))ᶜ)
    (by
      rw [← (toFinite _).cast_ncard_eq,← (toFinite _).cast_ncard_eq]
      exact_mod_cast q)
  refine ⟨fun x => if x ∈ S then f x else g x,?_,?_⟩
  · intro x hx y hy e
    exact i hx hy (by simpa [hx,hy] using e)
  intro x hx y hy e
  by_cases u : x ∈ S <;> by_cases v : y ∈ S <;> simp only [u,v,ite_true,ite_false] at e
  · exact i u v e
  · exact (a (show y ∈ T \ S from ⟨hy,v⟩) ⟨x,⟨u,hx⟩,e⟩).elim
  · exact (a (show x ∈ T \ S from ⟨hx,u⟩) ⟨y,⟨v,hy⟩,e.symm⟩).elim
  exact j ⟨hx,u⟩ ⟨hy,v⟩ e

def pushed (M : Matroid α) (S : Set α) (f : α → Grid k r) :=
  (fun H => f '' H) '' walls M r S

variable {f : α → Grid k r} {M : Matroid α}

theorem compatible (i : InjOn f S) (hr : 0 < r) (s : Small M r S)
    {c : α → Fin k} (h : Proper M S c) : Fits (pushed M S f) := by
  constructor
  · rintro _ ⟨H,a,rfl⟩ _ ⟨J,b,rfl⟩ v
    rw [← i.image_inter a.1 b.1,(i.mono (inter_subset_left.trans a.1)).ncard_image] at v
    rw [separated hr s a b v]
  rintro _ ⟨H,a,rfl⟩
  rw [(i.mono a.1).ncard_image]
  have b : Proper M H c := fun j =>
    Matroid.Indep.subset (h j) (fun _ u => ⟨a.1 u.1,u.2⟩)
  have v := limit c b (r := r-1) (fun _ sub m => Nat.le_sub_one_of_lt (a.2.1 sub m))
  calc
    H.ncard + k ≤ k*(r-1)+k := Nat.add_le_add_right v k
    _ = k*r := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_one_add_one_eq_of_pos hr]

theorem read_back (i : InjOn f S) (sm : Small M r S) {U : Board k r} (g : Clear (pushed M S f) U)
    {c : α → Fin k} (v : ∀ x, f x ∈ U (c x)) : Proper M S c := by
  intro j
  let X := {x ∈ S | c x = j}
  have p : X ⊆ S := fun _ a => a.1
  have q : f '' X ⊆ U j := by
    rintro _ ⟨x,h,rfl⟩
    exact h.2 ▸ v x
  have n := ncard_le_ncard q
  rw [(i.mono p).ncard_image,g.1.size] at n
  by_contra e
  obtain ⟨H,h,t⟩ := wall_of_dep p n e
  have l : f '' X = U j := eq_of_subset_of_ncard_le q (by
    rw [g.1.size,(i.mono p).ncard_image]
    by_contra! a
    exact e (sm p a))
  exact g.2 j (mem_image_of_mem _ h) (l ▸ image_mono t)
