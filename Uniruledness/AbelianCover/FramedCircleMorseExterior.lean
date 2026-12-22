import Uniruledness.AbelianCover.SequentialFramedCircleSurgeries

/-! A continuous radial cutoff and the corresponding framed closed
disk remove exactly the same points from the exterior. -/

namespace Uniruledness.AbelianCover

open Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M : Type} [TopologicalSpace M] {n : ℕ} [ChartedSpace (Euc (n + 2)) M]

/-- At a radius inside its prescribed range, a cutoff's closed
sublevel is precisely the image of the framed closed disk. -/
theorem framedCircleCutoff_closedSublevel
    (A : FramedInteriorCircleTube (J n) M (n + 1)) {a b : ℝ} (hab : a < b)
    (ρ : M → ℝ) (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (A.tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = A.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b)) :
    {x | ρ x ≤ a} = A.tube '' (univ ×ˢ closedBall (0 : Euc (n + 1)) a) := by
  ext x
  constructor
  · intro hx
    have hx' : x ∈ ρ ⁻¹' Iio b := (show ρ x ≤ a from hx).trans_lt hab
    obtain ⟨z, hz, rfl⟩ := hBelow ▸ hx'
    have hNorm := mem_ball_zero_iff.mp hz.2
    change ρ (A.tube z) ≤ a at hx
    rw [hRadius z.1 z.2 hNorm.le] at hx
    exact ⟨z, ⟨hz.1, mem_closedBall_zero_iff.mpr hx⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hNorm := mem_closedBall_zero_iff.mp hz.2
    change ρ (A.tube z) ≤ a
    rwa [hRadius z.1 z.2 (hNorm.trans hab.le)]

/-- If a Morse exterior is described by excluding the two closed
framed disks, it equals the exterior defined by the two cutoffs. -/
theorem circlePairSurgeryExterior_eq_morseExterior
    (A B : FramedInteriorCircleTube (J n) M (n + 1)) {a b : ℝ} (hab : a < b)
    {ρ₁ ρ₂ ρ : M → ℝ} (hρ₁ : Continuous ρ₁) (hρ₂ : Continuous ρ₂) (hρ : Continuous ρ)
    (hRadius₁ : ∀ p v, ‖v‖ ≤ b → ρ₁ (A.tube (p, v)) = ‖v‖)
    (hRadius₂ : ∀ p v, ‖v‖ ≤ b → ρ₂ (B.tube (p, v)) = ‖v‖)
    (hBelow₁ : ρ₁ ⁻¹' Iio b = A.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (hBelow₂ : ρ₂ ⁻¹' Iio b = B.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (s : ℝ)
    (hClosed : {x | ρ x ≤ s} = ⋃ i : Bool,
      (if i then B.tube else A.tube) '' (univ ×ˢ closedBall (0 : Euc (n + 1)) a)) :
    circlePairSurgeryExterior a hρ₁ hρ₂ = ⟨{x | s < ρ x}, isOpen_lt continuous_const hρ⟩ := by
  ext x
  have h₁ := framedCircleCutoff_closedSublevel A hab ρ₁ hRadius₁ hBelow₁
  have h₂ := framedCircleCutoff_closedSublevel B hab ρ₂ hRadius₂ hBelow₂
  have hMem : ρ x ≤ s ↔ ρ₁ x ≤ a ∨ ρ₂ x ≤ a := by
    change x ∈ {x | ρ x ≤ s} ↔ x ∈ {x | ρ₁ x ≤ a} ∨ x ∈ {x | ρ₂ x ≤ a}
    rw [hClosed, h₁, h₂]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (h | h)
      · exact mem_iUnion.mpr ⟨false, h⟩
      · exact mem_iUnion.mpr ⟨true, h⟩
  change (a < ρ₁ x ∧ a < ρ₂ x) ↔ s < ρ x
  rw [← not_le, ← not_le, ← not_le, hMem, not_or]

end

end Uniruledness.AbelianCover
