module
public import N.Build

@[expose] public section
namespace Shift

theorem wheel {m : ℕ} [NeZero m] (T : Types m) :
    (∀ p, tree (palette T p)) ∧
    ((∃ f, valid T f) ↔ m ∣ (marked (T false)).card * (marked (T true)).card) :=
  ⟨list_tree T,fun ⟨_,v⟩ => need v,suffice T⟩
