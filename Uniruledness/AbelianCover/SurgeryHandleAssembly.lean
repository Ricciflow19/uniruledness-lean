import Uniruledness.AbelianCover.CoordinateGeodesicStraightening
import Uniruledness.AbelianCover.SurgeryBaseStraightening
import Uniruledness.AbelianCover.SurgeryBaseCollarGlue
import Uniruledness.AbelianCover.SurgeryHandleCapCoordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Assemble the base deformation and handle cap with a normal collar. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Metric Set
open scoped ContDiff InnerProductSpace Topology

noncomputable section

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev V (I : Type*) := I → ℝ
private abbrev Indices (J : Type*) := PUnit.{1} ⊕ J
private abbrev Collar (I J : Type*) := V (Indices (I ⊕ J))
private abbrev MetricField (I J : Type*) := Collar I J → Matrix (Indices (I ⊕ J)) (Indices (I ⊕ J)) ℝ
private abbrev PoleOrthogonal (v : E) := (ℝ ∙ v)ᗮ

set_option maxHeartbeats 2500000 in
/-- A PSC geodesic collar with a thin normal factor and the induced
base metric extends across a base deformation and matches the
handle-side torpedo cap. The cap disk fills the base sphere and the
thin positive-curvature normal sphere remains a factor. -/
theorem exists_coordinateSurgeryHandle_of_normalCylinder
    (G₀ : MetricField I J) (z₀ : V (I ⊕ J)) (a : V I → Matrix I I ℝ) (b₀ : V J → Matrix J J ℝ)
    (ha : positiveSmoothCoordinateMetricAt a (firstCoordinateProjection z₀))
    (haSymm : ∀ x i j, a x i j = a x j i) (hbSymm : ∀ y i j, b₀ y i j = b₀ y j i)
    (hbPD : (b₀ (secondCoordinateProjection z₀)).PosDef)
    (hbSmooth : ∀ i j, ContDiffAt ℝ ∞ (fun y => b₀ y i j) (secondCoordinateProjection z₀))
    (hTube : ∀ R : ℝ, 0 < R →
      ∃ (S ρ T₀ d : ℝ) (H₀ : MetricField I J), 0 < ρ ∧ ρ < S ∧ ρ < R ∧ 0 < T₀ ∧
        (∀ s < 2 * S, positiveSmoothCoordinateMetricAt H₀ (collarCoordinatePoint s z₀)) ∧
        (∀ s ∈ Ioo S (2 * S), H₀ =ᶠ[𝓝 (collarCoordinatePoint s z₀)]
          coordinateMetricPullback G₀ (coordinateCollarRadialShift d)) ∧
        ∀ s < -T₀, H₀ =ᶠ[𝓝 (collarCoordinatePoint s z₀)] collarCoordinateMetric
          (fun _ => productCoordinateMetric (fun x => ρ ^ 2 • a x) b₀))
    (A : E →L[ℝ] V K) (hA : ∀ u w, A u ⬝ᵥ A w = ⟪u, w⟫_ℝ) {v : E} (hv : ‖v‖ = 1)
    (e : V J →L[ℝ] PoleOrthogonal v) (he : ∀ x y, ⟪e x, e y⟫_ℝ = x ⬝ᵥ y)
    (hCard : Fintype.card (Indices (J ⊕ I)) = Fintype.card (K ⊕ I)) :
    ∃ (S ρ T d C : ℝ) (H : MetricField I J), 0 < ρ ∧ ρ < S ∧ 0 < T ∧ 0 < C ∧
      let cap := productCoordinateMetric (fun x : V K => C⁻¹ • torpedoConformalMetric x) (fun y => ρ ^ 2 • a y)
      let F := surgeryHandleCapMap A v e T
      (∀ s < 2 * S, positiveSmoothCoordinateMetricAt H (collarCoordinatePoint s z₀)) ∧
      (∀ s ∈ Ioo S (2 * S), H =ᶠ[𝓝 (collarCoordinatePoint s z₀)]
        coordinateMetricPullback G₀ (coordinateCollarRadialShift d)) ∧
      (∀ z : V (K ⊕ I), firstCoordinateProjection z ∈ closedBall 0 (Real.exp 2) →
        secondCoordinateProjection z = firstCoordinateProjection z₀ → positiveSmoothCoordinateMetricAt cap z) ∧
      ∀ s ∈ Ioo (-T - 1) (-T),
        let q := collarCoordinatePoint s z₀
        positiveSmoothCoordinateMetricAt cap (F q) ∧ H =ᶠ[𝓝 q] coordinateMetricPullback cap F ∧
        ∃ f : OpenPartialHomeomorph (Collar I J) (V (K ⊕ I)),
          q ∈ f.source ∧ (f : Collar I J → V (K ⊕ I)) = F ∧
          ContDiffAt ℝ ∞ F q ∧ ContDiffAt ℝ ∞ f.symm (F q) := by
  let x₀ := firstCoordinateProjection z₀
  let y₀ := secondCoordinateProjection z₀
  let b₁ : V J → Matrix J J ℝ := conformalCoordinateMetric roundStereographicScale
  have hb₁PD : (b₁ y₀).PosDef := Matrix.PosDef.one.smul (roundStereographicScale_pos y₀)
  have hb₁Symm (y : V J) (i j : J) : b₁ y i j = b₁ y j i := by
    simp [b₁, conformalCoordinateMetric, Matrix.one_apply, eq_comm]
  have hb₁Smooth (i j : J) : ContDiffAt ℝ ∞ (fun y => b₁ y i j) y₀ := roundStereographicMetric_smoothAt y₀ i j
  have haK (x : V I) (hx : x ∈ ({x₀} : Set (V I))) : positiveSmoothCoordinateMetricAt a x :=
    (mem_singleton_iff.mp hx).symm ▸ ha
  obtain ⟨C, c₀, hC, hc₀, hCap⟩ := exists_positiveSurgeryHandleCap_normal_first_overlap A hA hv e he a
    (L := {x₀}) isCompact_singleton haK hCard
  have hStraight := coordinateSurgery_family_eventually_exists_base_straightening (Λ := Unit)
    (fun _ => a) (fun _ => b₀) (fun _ => b₁) (fun _ => {x₀}) (fun _ => {y₀})
    (fun _ => isCompact_singleton) (fun _ => isCompact_singleton) (fun _ => haK)
    (fun _ => haSymm) (fun _ => hbSymm) (fun _ => hb₁Symm)
    (fun _ _ hy => (mem_singleton_iff.mp hy).symm ▸ hbPD)
    (fun _ _ hy => (mem_singleton_iff.mp hy).symm ▸ hb₁PD)
    (fun _ _ hy => (mem_singleton_iff.mp hy).symm ▸ hbSmooth)
    (fun _ _ hy => (mem_singleton_iff.mp hy).symm ▸ hb₁Smooth)
  have hSq : Tendsto (fun ρ : ℝ => ρ ^ 2) (𝓝 0) (𝓝 0) := by
    have hPow : Continuous (fun ρ : ℝ => ρ ^ 2) := continuous_id.pow 2
    have hAt := hPow.continuousAt.tendsto (x := (0 : ℝ))
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hAt
  have hSmall : ∀ᶠ ρ in 𝓝 0, ρ ^ 2 < c₀ :=
    hSq.eventually (isOpen_Iio.eventually_mem (show (0 : ℝ) ∈ Iio c₀ from hc₀))
  obtain ⟨R, hR, hNear⟩ := Metric.eventually_nhds_iff.mp (hSmall.and (hSq.eventually hStraight))
  obtain ⟨S, ρ, T₀, d, H₀, hρ, hS, hρR, hT₀, hH₀, hOuter₀, hInner₀⟩ := hTube R hR
  have hDist : dist ρ 0 < R := by simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_pos hρ] using hρR
  obtain ⟨hρCap, hStr⟩ := hNear hDist
  obtain ⟨T₁, τ, hT₁, _, _, hτInner, hτOuter, hPSC⟩ := hStr (sq_pos_of_pos hρ)
  let B (t : ℝ) := productCoordinateMetric (fun x : V I => ρ ^ 2 • a x)
    (fun y => (1 - τ t) • b₀ y + τ t • b₁ y)
  let P₀ := productCoordinateMetric (fun x : V I => ρ ^ 2 • a x) b₀
  let P₁ := productCoordinateMetric (fun x : V I => ρ ^ 2 • a x) b₁
  have hSymm (t : ℝ) (z : V (I ⊕ J)) (i j : I ⊕ J) : B t z i j = B t z j i := by
    rcases i with i | i <;> rcases j with j | j <;>
      simp [B, productCoordinateMetric, haSymm, hbSymm, hb₁Symm]
  have hB₀ (t : ℝ) (ht : t ≤ 0) : B t = P₀ := by
    simp only [B, P₀, hτInner t ht, sub_zero, one_smul, zero_smul, add_zero]
  have hB₁ (t : ℝ) (ht : T₁ ≤ t) : B t = P₁ := by
    simp only [B, P₁, hτOuter t ht, sub_self, zero_smul, one_smul, zero_add]
  obtain ⟨H, hH, hExt, hInt⟩ := exists_coordinateSurgeryCollar_glue_baseChange H₀ B P₀ P₁ z₀ T₀ T₁ S
    hT₀ hT₁ (hρ.trans hS) hH₀ hInner₀ (fun s => hPSC () s z₀ (mem_singleton x₀) (mem_singleton y₀)) hSymm hB₀ hB₁
  let T := T₀ + 2 + T₁
  obtain ⟨hFullCap, hOverlap⟩ := hCap (ρ ^ 2) T (sq_pos_of_pos hρ) hρCap.le
  refine ⟨S, ρ, T, d, C, H, hρ, hS, by dsimp [T]; positivity, hC,
    hH, fun s hs => (hExt s hs).trans (hOuter₀ s hs), ?_, ?_⟩
  · intro z hz hEq
    exact hFullCap z hz (mem_singleton_iff.mpr hEq)
  · intro s hs
    obtain ⟨hPos, hF, ⟨D, hD⟩, hEq⟩ := hOverlap s hs z₀ (mem_singleton x₀)
    let f := hF.toOpenPartialHomeomorph _ hD (by simp)
    exact ⟨hPos, (hInt s hs.2).trans hEq.symm, f,
      hF.mem_toOpenPartialHomeomorph_source hD (by simp), rfl, hF, hF.to_localInverse hD (by simp)⟩

end

end Uniruledness.AbelianCover
