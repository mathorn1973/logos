import Logos.Logic.FrameConditions

universe u

namespace Logos

/-! # The modal status of a modal statement

Logic-layer part of `necessary-contingency-1` (contract section 5.1). One
result, on arbitrary frames and with no frame condition. -/

/-- For any statement at any world, either its possible failure is necessary
there, or its necessity is possible there.

This is excluded middle together with the duality of `box` and `diamond`. It
uses no frame condition and carries little. It fixes the only alternative to
principle 5 at a world: if `diamond (not φ)` is not necessary at `a`, then at
some world accessible from `a` the statement `φ` is necessary. -/
theorem box_diamond_not_or_diamond_box (F : Frame.{u}) (φ : Formula F) (a : F.World) :
    box F (diamond F (mNot F φ)) a ∨ diamond F (box F φ) a := by
  rcases Classical.em (box F (diamond F (mNot F φ)) a) with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    apply Classical.byContradiction
    intro hNo
    apply h
    intro v hv
    apply Classical.byContradiction
    intro hNotPossible
    apply hNo
    refine ⟨v, hv, ?_⟩
    intro t ht
    apply Classical.byContradiction
    intro hNotφ
    exact hNotPossible ⟨t, ht, hNotφ⟩

end Logos
