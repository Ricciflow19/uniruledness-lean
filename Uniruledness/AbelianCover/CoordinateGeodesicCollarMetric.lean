import Uniruledness.AbelianCover.CoordinateNormalGeodesicVariation
import Uniruledness.AbelianCover.CollarBending

/-! The actual pullback metric in geodesic collar coordinates. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ
private abbrev Indices (J : Type*) := PUnit.{1} ⊕ J

/-- The metric induced by the position map on a slice of a geodesic variation. -/
def coordinateGeodesicSlicePullbackMetric (g : V I → Matrix I I ℝ)
    (Ψ : ℝ × V J → V I × V I) (t : ℝ) (p : V J) : Matrix J J ℝ :=
  Matrix.of fun i j => coordinateVariationMetricPair g (fun q => (Ψ q).1) (t, p)
    (0, Pi.single i 1) (0, Pi.single j 1)

/-- The full pullback of the coordinate metric by the position map of a
geodesic variation, with time as the radial coordinate. -/
def coordinateGeodesicCollarPullbackMetric (g : V I → Matrix I I ℝ)
    (Ψ : ℝ × V J → V I × V I) (z : V (Indices J)) : Matrix (Indices J) (Indices J) ℝ :=
  Matrix.of fun i j => coordinateVariationMetricPair g
    (fun q => (Ψ (collarCoordinateComponents q)).1) z (Pi.single i 1) (Pi.single j 1)

/-- Unit radial speed and orthogonality to the slices put the full pullback
in the form `dt² + h(t)`, where `h` is the induced slice metric. -/
theorem coordinateGeodesicCollarPullbackMetric_eq_collarCoordinateMetric
    (g : V I → Matrix I I ℝ) (Ψ : ℝ × V J → V I × V I) (z : V (Indices J))
    (hΨ : DifferentiableAt ℝ Ψ (collarCoordinateComponents z))
    (hSymm : ∀ i j, g (Ψ (collarCoordinateComponents z)).1 i j = g (Ψ (collarCoordinateComponents z)).1 j i)
    (hRadial : coordinateVariationMetricPair g (fun q => (Ψ q).1)
      (collarCoordinateComponents z) (1, 0) (1, 0) = 1)
    (hMixed : ∀ w : V J, coordinateVariationMetricPair g (fun q => (Ψ q).1)
      (collarCoordinateComponents z) (1, 0) (0, w) = 0) :
    coordinateGeodesicCollarPullbackMetric g Ψ z =
      collarCoordinateMetric (coordinateGeodesicSlicePullbackMetric g Ψ) z := by
  let F : ℝ × V J → V I := fun q => (Ψ q).1
  let C := collarCoordinateComponents (I := J)
  have hDer : fderiv ℝ (F ∘ C) z = (fderiv ℝ F (C z)).comp C :=
    (hΨ.fst.hasFDerivAt.comp z C.hasFDerivAt).fderiv
  have hEntry (i j : Indices J) : coordinateGeodesicCollarPullbackMetric g Ψ z i j =
      coordinateVariationMetricPair g F (C z) (C (Pi.single i 1)) (C (Pi.single j 1)) := by
    change coordinateVariationMetricPair g (F ∘ C) z (Pi.single i 1) (Pi.single j 1) = _
    simp only [coordinateVariationMetricPair, hDer, ContinuousLinearMap.comp_apply, Function.comp_apply]
  have hSwap (u w : ℝ × V J) : coordinateVariationMetricPair g F (C z) u w =
      coordinateVariationMetricPair g F (C z) w u :=
    coordinateMetricPair_symm (g (F (C z))) hSymm (fderiv ℝ F (C z) u) (fderiv ℝ F (C z) w)
  ext (i | i) (j | j)
  · cases i
    cases j
    rw [hEntry, show C (Pi.single (.inl PUnit.unit) 1) = (1, 0) from collarCoordinateComponents_single_normal]
    simpa only [collarCoordinateMetric, Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq] using hRadial
  · cases i
    rw [hEntry, show C (Pi.single (.inl PUnit.unit) 1) = (1, 0) from collarCoordinateComponents_single_normal,
      show C (Pi.single (.inr j) 1) = (0, Pi.single j 1) from collarCoordinateComponents_single_tangent j]
    simpa only [collarCoordinateMetric, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] using hMixed (Pi.single j 1)
  · cases j
    rw [hEntry, hSwap, show C (Pi.single (.inl PUnit.unit) 1) = (1, 0) from collarCoordinateComponents_single_normal,
      show C (Pi.single (.inr i) 1) = (0, Pi.single i 1) from collarCoordinateComponents_single_tangent i]
    simpa only [collarCoordinateMetric, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] using hMixed (Pi.single i 1)
  · rw [hEntry, show C (Pi.single (.inr i) 1) = (0, Pi.single i 1) from collarCoordinateComponents_single_tangent i,
      show C (Pi.single (.inr j) 1) = (0, Pi.single j 1) from collarCoordinateComponents_single_tangent j]
    rfl

/-- A family of geodesics with smooth unit normal initial data realizes the
unit radial collar metric as an actual pullback on a neighborhood. -/
theorem exists_coordinateUnitNormalGeodesicCollar (g : V I → Matrix I I ℝ)
    {W : Set (V I)} (hW : IsOpen W) (s n : V J → V I) (p₀ : V J)
    (hp₀ : s p₀ ∈ W) (hDet : IsUnit (g (s p₀)).det)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) W)
    (hSymm : ∀ y ∈ W, ∀ i j, g y i j = g y j i)
    (hs : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ s p) (hn : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ n p)
    (hNormal : ∀ᶠ p in 𝓝 p₀, n p ⬝ᵥ (g (s p) *ᵥ n p) = 1 ∧
      ∀ w : V J, n p ⬝ᵥ (g (s p) *ᵥ fderiv ℝ s p w) = 0) :
    ∃ (U : Set (V J)) (ε : ℝ) (Ψ : ℝ × V J → V I × V I), IsOpen U ∧ p₀ ∈ U ∧ 0 < ε ∧
      (∀ p ∈ U, Ψ (0, p) = (s p, n p)) ∧
      ∀ t ∈ Ioo (-ε) ε, ∀ p ∈ U,
        ContDiffAt ℝ ∞ Ψ (t, p) ∧
        HasDerivAt (fun u => Ψ (u, p)) (coordinateGeodesicVectorField g (Ψ (t, p))) t ∧
        coordinateGeodesicCollarPullbackMetric g Ψ (collarCoordinatePoint t p) =
          collarCoordinateMetric (coordinateGeodesicSlicePullbackMetric g Ψ) (collarCoordinatePoint t p) := by
  obtain ⟨U, ε, Ψ, hU, hpU, hε, hInit, hOde⟩ :=
    exists_coordinateUnitNormalGeodesicVariation g hW s n p₀ hp₀ hDet hg hSymm hs hn hNormal
  refine ⟨U, ε, Ψ, hU, hpU, hε, hInit, fun t ht p hp => ?_⟩
  obtain ⟨hΨ, hDer, hΨW, hRadial, hMixed⟩ := hOde t ht p hp
  refine ⟨hΨ, hDer, coordinateGeodesicCollarPullbackMetric_eq_collarCoordinateMetric g Ψ _ ?_ ?_ ?_ ?_⟩
  · simpa only [collarCoordinateComponents_point] using hΨ.differentiableAt (by simp)
  · simpa only [collarCoordinateComponents_point] using hSymm (Ψ (t, p)).1 hΨW
  · simpa only [collarCoordinateComponents_point] using hRadial
  · simpa only [collarCoordinateComponents_point] using hMixed

end

end Uniruledness.AbelianCover
