import Uniruledness.AbelianCover.CoordinateGeodesicStraightenedCollar
import Uniruledness.AbelianCover.PositiveTorpedoCollarOverlap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A geodesic surgery collar matched to an actual torpedo cap. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Metric Set
open scoped ContDiff InnerProductSpace Topology

noncomputable section

variable {M I J K : Type*} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev V (I : Type*) := I → ℝ
private abbrev Slice (I J : Type*) := V (I ⊕ J)
private abbrev Param (I J : Type*) := ℝ × Slice I J
private abbrev Indices (J : Type*) := PUnit.{1} ⊕ J
private abbrev PoleOrthogonal (v : E) := (ℝ ∙ v)ᗮ

set_option maxHeartbeats 1500000 in
/-- The local geodesic surgery metric has an exact outer overlap with
the original ambient metric and an exact inner overlap with an actual
positive-scalar-curvature torpedo cap. The cap transition has a smooth
local inverse at each point of the inner overlap on the indicated axis. -/
theorem exists_coordinateGeodesicCappedCollar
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
    (hbSymm : ∀ y i j, b y i j = b y j i)
    (A : E →L[ℝ] V K) (hA : ∀ u w, A u ⬝ᵥ A w = ⟪u, w⟫_ℝ) {v : E} (hv : ‖v‖ = 1)
    (e : V I →L[ℝ] PoleOrthogonal v) (he : ∀ x y, ⟪e x, e y⟫_ℝ = x ⬝ᵥ y)
    (hK : 3 ≤ Fintype.card K) (hCapCard : Fintype.card (Indices (I ⊕ J)) = Fintype.card (K ⊕ J))
    {L : Set (V J)} (hL : IsCompact L) (hz₀ : secondCoordinateProjection z₀ ∈ L)
    (hbPD : ∀ y ∈ L, (b y).PosDef)
    (hbSmooth : ∀ y ∈ L, ∀ i j, ContDiffAt ℝ ∞ (fun z => b z i j) y) :
    ∃ (S ρ T d c : ℝ) (H : V (Indices (I ⊕ J)) → Matrix (Indices (I ⊕ J)) (Indices (I ⊕ J)) ℝ),
      0 < ρ ∧ ρ < S ∧ 0 < T ∧ 0 < c ∧
      let cap := productCoordinateMetric (fun x : V K => c • torpedoConformalMetric x) b
      let F := torpedoProductCollarMap A v e ρ (2 + T / ρ)
      (∀ s < 2 * S, positiveSmoothCoordinateMetricAt H (collarCoordinatePoint s z₀)) ∧
      (∀ s ∈ Ioo S (2 * S), H =ᶠ[𝓝 (collarCoordinatePoint s z₀)]
        coordinateMetricPullback (coordinateGeodesicCollarPullbackMetric g Ψ) (coordinateCollarRadialShift d)) ∧
      (∀ z : V (K ⊕ J), firstCoordinateProjection z ∈ closedBall 0 (Real.exp 2) → secondCoordinateProjection z ∈ L →
        positiveSmoothCoordinateMetricAt cap z) ∧
      ∀ s ∈ Ioo (-T - ρ) (-T),
        let q := collarCoordinatePoint s z₀
        positiveSmoothCoordinateMetricAt cap (F q) ∧ H =ᶠ[𝓝 q] coordinateMetricPullback cap F ∧
        ∃ f : OpenPartialHomeomorph (V (Indices (I ⊕ J))) (V (K ⊕ J)),
          q ∈ f.source ∧ (f : V (Indices (I ⊕ J)) → V (K ⊕ J)) = F ∧
          ContDiffAt ℝ ∞ F q ∧ ContDiffAt ℝ ∞ f.symm (F q) := by
  obtain ⟨C, c₀, hC, hc₀, hCap⟩ := exists_positiveTorpedoProductCollar_overlap A hA hv e he b hK hCapCard hL hbPD hbSmooth
  let R := min 1 (C * c₀)
  obtain ⟨S, ρ, T, d, H, hρ, hS, hρR, hT, hH, hOuter, hInner⟩ :=
    exists_coordinateGeodesicStraightenedCollar g Ψ z₀ b hDim hCard hΨ hg hPD hAmbient hCollar hAngular₀
      hMixed₀ hRound hBase (hbPD _ hz₀) (hbSmooth _ hz₀) hbSymm (show 0 < R from lt_min zero_lt_one (mul_pos hC hc₀))
  have hρOne : ρ < 1 := hρR.trans_le (min_le_left _ _)
  have hρScale : ρ < C * c₀ := hρR.trans_le (min_le_right _ _)
  have hSmall : ρ ^ 2 / C ≤ c₀ := by
    apply (div_le_iff₀ hC).mpr
    nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hρOne.le)]
  have hc := div_pos (sq_pos_of_pos hρ) hC
  obtain ⟨hPSC, hOverlap⟩ := hCap ρ T hρ hSmall
  refine ⟨S, ρ, T, d, ρ ^ 2 / C, H, hρ, hS, hT, hc, hH, hOuter, hPSC, ?_⟩
  intro s hs
  obtain ⟨hPos, ⟨D, hD⟩, hEq⟩ := hOverlap s hs z₀ hz₀
  let q := collarCoordinatePoint s z₀
  have hF := torpedoProductCollarMap_contDiffAt A hv e ρ (2 + T / ρ) q
  let f := hF.toOpenPartialHomeomorph _ hD (by simp)
  exact ⟨hPos, (hInner s hs.2).trans hEq.symm, f,
    hF.mem_toOpenPartialHomeomorph_source hD (by simp), rfl, hF, hF.to_localInverse hD (by simp)⟩

end

end Uniruledness.AbelianCover
