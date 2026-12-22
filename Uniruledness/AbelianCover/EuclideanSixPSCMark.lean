import Uniruledness.AbelianCover.DiffeomorphismPSC
import Uniruledness.AbelianCover.RealLinearManifoldModel
import Uniruledness.AbelianCover.MorseCriticalBandPSC

/-! A PSC metric on a six-dimensional Euclidean marked manifold,
and its compatibility with the native regular-level atlas. -/

namespace Uniruledness.AbelianCover

open Bundle Function Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev E₆ := EuclideanSpace ℝ (Fin 6)
private abbrev H := 𝓘(ℝ, E₆)
private abbrev L := 𝓘(ℝ, Fin 6 → ℝ)
private abbrev coord := (EuclideanSpace.equiv (Fin 6) ℝ)

/-- Positive scalar curvature in the real-coordinate chart
induced from a six-dimensional Euclidean marked atlas. -/
def HasEuclideanSixPSC (X : Type) [TopologicalSpace X] [ChartedSpace E₆ X] [IsManifold H ∞ X] : Prop :=
  letI := realLinearChartedSpace (M := X) coord
  letI := realLinearChartedSpace_isManifold (M := X) (n := ∞) coord
  ∃ G : ContMDiffRiemannianMetric L ∞ (Fin 6 → ℝ) (TangentSpace (M := X) L),
    ∀ x : X, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G x)
      (chartAt (Fin 6 → ℝ) x x)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace E₆ X] [ChartedSpace E₆ Y] [IsManifold H ∞ X] [IsManifold H ∞ Y]

set_option maxHeartbeats 5100000 in
/-- PSC pulls back across any diffeomorphism of the native
Euclidean marked manifolds. -/
theorem HasEuclideanSixPSC.of_diffeomorph (D : X ≃ₘ^∞⟮H, H⟯ Y)
    (hY : HasEuclideanSixPSC Y) : HasEuclideanSixPSC X := by
  let DX := diffeomorphToRealLinearChartedSpace (M := X) (n := ∞) coord
  let DY := diffeomorphToRealLinearChartedSpace (M := Y) (n := ∞) coord
  let := realLinearChartedSpace (M := X) coord
  let := realLinearChartedSpace (M := Y) coord
  let := realLinearChartedSpace_isManifold (M := X) (n := ∞) coord
  let := realLinearChartedSpace_isManifold (M := Y) (n := ∞) coord
  let E := (DX.symm.trans D).trans DY
  obtain ⟨G, hG⟩ := hY
  exact ⟨diffeomorphPullbackRiemannianMetric E G,
    fun x => diffeomorphPullbackRiemannianMetric_positive E G x (hG (E x))⟩

variable {I W : Type} [Fintype I] [DecidableEq I] [TopologicalSpace W]
  [ChartedSpace (I → ℝ) W] [IsManifold 𝓘(ℝ, I → ℝ) ∞ W] {f : W → ℝ} {a : ℝ}

set_option maxHeartbeats 5500000 in
/-- A smooth Euclidean marking of a regular level transfers PSC
to that level in its original sliced atlas. -/
theorem RegularLevelAtlas.psc_of_euclidean_mark
    (A : RegularLevelAtlas (I := I) f a 6)
    (hX : HasEuclideanSixPSC X) :
    letI := A.chartedSpace
    ∀ _D : X ≃ₘ^∞⟮H, L⟯ {x // f x = a}, A.HasPositiveScalarCurvature := by
  let := A.chartedSpace
  let := A.isManifold
  intro D
  let DX := diffeomorphToRealLinearChartedSpace (M := X) (n := ∞) coord
  let := realLinearChartedSpace (M := X) coord
  let := realLinearChartedSpace_isManifold (M := X) (n := ∞) coord
  let E := D.symm.trans DX
  obtain ⟨G, hG⟩ := hX
  exact ⟨diffeomorphPullbackRiemannianMetric E G,
    fun x => diffeomorphPullbackRiemannianMetric_positive E G x (hG (E x))⟩

/-- The PSC metric on the original sliced level transfers back
to its Euclidean marking. -/
theorem RegularLevelAtlas.euclidean_mark_psc
    (A : RegularLevelAtlas (I := I) f a 6) (hA : A.HasPositiveScalarCurvature) :
    letI := A.chartedSpace
    ∀ _D : X ≃ₘ^∞⟮H, L⟯ {x // f x = a}, HasEuclideanSixPSC X := by
  let := A.chartedSpace
  let := A.isManifold
  intro D
  let DX := diffeomorphToRealLinearChartedSpace (M := X) (n := ∞) coord
  let := realLinearChartedSpace (M := X) coord
  let := realLinearChartedSpace_isManifold (M := X) (n := ∞) coord
  let E := DX.symm.trans D
  obtain ⟨G, hG⟩ := hA
  exact ⟨diffeomorphPullbackRiemannianMetric E G,
    fun x => diffeomorphPullbackRiemannianMetric_positive E G x (hG (E x))⟩

end

end Uniruledness.AbelianCover
