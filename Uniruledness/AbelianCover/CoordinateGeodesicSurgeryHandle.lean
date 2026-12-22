import Uniruledness.AbelianCover.CoordinateGeodesicStraightenedCollar
import Uniruledness.AbelianCover.SurgeryHandleAssembly

/-! The handle-side cap of an actual geodesic surgery collar. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Metric Set
open scoped ContDiff InnerProductSpace Topology

noncomputable section

variable {M I J K : Type*} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev V (I : Type*) := I → ℝ
private abbrev Slice (I J : Type*) := V (I ⊕ J)
private abbrev Param (I J : Type*) := ℝ × Slice I J
private abbrev Indices (J : Type*) := PUnit.{1} ⊕ J
private abbrev Collar (I J : Type*) := V (Indices (I ⊕ J))
private abbrev MetricField (I J : Type*) := Collar I J → Matrix (Indices (I ⊕ J)) (Indices (I ⊕ J)) ℝ
private abbrev PoleOrthogonal (v : E) := (ℝ ∙ v)ᗮ

set_option maxHeartbeats 1800000 in
/-- An actual geodesic tube can be bent, straightened, and matched to
the handle-side cap with exact PSC overlaps. The cap fills the base
sphere and retains the thin normal sphere. -/
theorem exists_coordinateGeodesicSurgeryHandle
    (g : V M → Matrix M M ℝ) (Ψ : Param I J → V M × V M) (z₀ : Slice I J)
    (b : V J → Matrix J J ℝ) (hDim : 1 < Fintype.card I)
    (hCard : Fintype.card (Indices (I ⊕ J)) = Fintype.card M)
    (hΨ : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ Ψ p)
    (hg : ∀ᶠ y in 𝓝 (Ψ (0, z₀)).1, ∀ a b, ContDiffAt ℝ ∞ (fun w => g w a b) y)
    (hPD : ∀ᶠ y in 𝓝 (Ψ (0, z₀)).1, (g y).PosDef)
    (hAmbient : 0 < coordinateScalarCurvature g (coordinateChristoffel g) (Ψ (0, z₀)).1)
    (hCollar : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀),
      coordinateGeodesicCollarPullbackMetric g Ψ (collarCoordinatePoint p.1 p.2) =
        collarCoordinateMetric (coordinateGeodesicSlicePullbackMetric g Ψ) (collarCoordinatePoint p.1 p.2))
    (hAngular₀ : ∀ᶠ z in 𝓝 z₀, ∀ i, coordinateGeodesicAngularDifferential Ψ i (0, z) = 0)
    (hMixed₀ : ∀ᶠ z in 𝓝 z₀, ∀ i j,
      fderiv ℝ (coordinateGeodesicAngularDifferential Ψ i) (0, z) (1, 0) ⬝ᵥ
        (g (Ψ (0, z)).1 *ᵥ coordinateGeodesicTangentDifferential Ψ j (0, z)) = 0)
    (hRound : ∀ᶠ z in 𝓝 z₀, ∀ i j,
      fderiv ℝ (coordinateGeodesicAngularDifferential Ψ i) (0, z) (1, 0) ⬝ᵥ
        (g (Ψ (0, z)).1 *ᵥ fderiv ℝ (coordinateGeodesicAngularDifferential Ψ j) (0, z) (1, 0)) =
        conformalCoordinateMetric roundStereographicScale (firstCoordinateProjection z) i j)
    (hBase : ∀ᶠ z in 𝓝 z₀, ∀ i j, coordinateGeodesicTangentDifferential Ψ i (0, z) ⬝ᵥ
      (g (Ψ (0, z)).1 *ᵥ coordinateGeodesicTangentDifferential Ψ j (0, z)) = b (secondCoordinateProjection z) i j)
    (hbPD : (b (secondCoordinateProjection z₀)).PosDef)
    (hbSmooth : ∀ i j, ContDiffAt ℝ ∞ (fun y => b y i j) (secondCoordinateProjection z₀))
    (hbSymm : ∀ y i j, b y i j = b y j i)
    (A : E →L[ℝ] V K) (hA : ∀ u w, A u ⬝ᵥ A w = ⟪u, w⟫_ℝ) {v : E} (hv : ‖v‖ = 1)
    (e : V J →L[ℝ] PoleOrthogonal v) (he : ∀ x y, ⟪e x, e y⟫_ℝ = x ⬝ᵥ y)
    (hCapCard : Fintype.card (Indices (J ⊕ I)) = Fintype.card (K ⊕ I)) :
    ∃ (S ρ T d C : ℝ) (H : MetricField I J), 0 < ρ ∧ ρ < S ∧ 0 < T ∧ 0 < C ∧
      let cap := productCoordinateMetric (fun x : V K => C⁻¹ • torpedoConformalMetric x)
        (fun y => ρ ^ 2 • conformalCoordinateMetric roundStereographicScale y)
      let F := surgeryHandleCapMap A v e T
      (∀ s < 2 * S, positiveSmoothCoordinateMetricAt H (collarCoordinatePoint s z₀)) ∧
      (∀ s ∈ Ioo S (2 * S), H =ᶠ[𝓝 (collarCoordinatePoint s z₀)]
        coordinateMetricPullback (coordinateGeodesicCollarPullbackMetric g Ψ) (coordinateCollarRadialShift d)) ∧
      (∀ z : V (K ⊕ I), firstCoordinateProjection z ∈ closedBall 0 (Real.exp 2) →
        secondCoordinateProjection z = firstCoordinateProjection z₀ → positiveSmoothCoordinateMetricAt cap z) ∧
      ∀ s ∈ Ioo (-T - 1) (-T),
        let q := collarCoordinatePoint s z₀
        positiveSmoothCoordinateMetricAt cap (F q) ∧ H =ᶠ[𝓝 q] coordinateMetricPullback cap F ∧
        ∃ f : OpenPartialHomeomorph (Collar I J) (V (K ⊕ I)),
          q ∈ f.source ∧ (f : Collar I J → V (K ⊕ I)) = F ∧
          ContDiffAt ℝ ∞ F q ∧ ContDiffAt ℝ ∞ f.symm (F q) := by
  let a : V I → Matrix I I ℝ := conformalCoordinateMetric roundStereographicScale
  let x₀ := firstCoordinateProjection z₀
  have ha : positiveSmoothCoordinateMetricAt a x₀ :=
    ⟨Matrix.PosDef.one.smul (roundStereographicScale_pos x₀),
      roundStereographicMetric_smoothAt x₀, roundStereographicScalarCurvature_pos x₀ hDim⟩
  have haSymm (x : V I) (i j : I) : a x i j = a x j i := by
    simp [a, conformalCoordinateMetric, Matrix.one_apply, eq_comm]
  exact exists_coordinateSurgeryHandle_of_normalCylinder (coordinateGeodesicCollarPullbackMetric g Ψ) z₀ a b ha
    haSymm hbSymm hbPD hbSmooth (fun _ hR => exists_coordinateGeodesicStraightenedCollar g Ψ z₀ b hDim hCard
      hΨ hg hPD hAmbient hCollar hAngular₀ hMixed₀ hRound hBase hbPD hbSmooth hbSymm hR)
    A hA hv e he hCapCard

end

end Uniruledness.AbelianCover
