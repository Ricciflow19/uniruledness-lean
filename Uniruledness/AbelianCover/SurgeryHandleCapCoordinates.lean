import Uniruledness.AbelianCover.PositiveSurgeryHandleCap

/-! Matching the handle cap in the original normal-first collar coordinates. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Metric Set
open scoped ContDiff InnerProductSpace Topology

noncomputable section

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev V (I : Type*) := I → ℝ
private abbrev Radial := PUnit.{1}
private abbrev Collar (I J : Type*) := V (Radial ⊕ (I ⊕ J))
private abbrev PoleOrthogonal (v : E) := (ℝ ∙ v)ᗮ

private def collarSwapIndices : Radial ⊕ (I ⊕ J) ≃ Radial ⊕ (J ⊕ I) :=
  Equiv.sumCongr (Equiv.refl Radial) (Equiv.sumComm I J)

/-- Swap the two slice factors while fixing the radial coordinate. -/
def coordinateCollarSwap : Collar I J ≃L[ℝ] Collar J I := coordinateReindexEquiv collarSwapIndices

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem coordinateCollarSwap_point (s : ℝ) (z : V (I ⊕ J)) :
    coordinateCollarSwap (collarCoordinatePoint s z) = collarCoordinatePoint s (coordinateReindex (Equiv.sumComm I J) z) := by
  funext i
  cases i <;> rfl

/-- The slice-factor swap pulls a product cylinder back to the same
product cylinder with the factors in the opposite order. -/
theorem coordinateMetricPullback_collarSwap (g : V I → Matrix I I ℝ) (h : V J → Matrix J J ℝ)
    (z : Collar I J) :
    coordinateMetricPullback (collarCoordinateMetric (fun _ => productCoordinateMetric h g))
      coordinateCollarSwap z = collarCoordinateMetric (fun _ => productCoordinateMetric g h) z := by
  ext i j
  calc
    _ = collarCoordinateMetric (fun _ => productCoordinateMetric h g)
          (coordinateCollarSwap z) (collarSwapIndices i) (collarSwapIndices j) :=
      coordinateMetricPullback_reindex _ collarSwapIndices z i j
    _ = _ := by
      rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> rfl

/-- The map from a collar with normal sphere coordinates first to the
handle, where the disk coordinates are grouped first. -/
def surgeryHandleCapMap (A : E →L[ℝ] V K) (v : E) (e : V J →L[ℝ] PoleOrthogonal v) (T : ℝ) :
    Collar I J → V (K ⊕ I) :=
  torpedoProductCollarMap A v e 1 (2 + T) ∘ coordinateCollarSwap

set_option maxHeartbeats 1700000 in
/-- The exact product at the inner end of the base straightening
matches the positively curved handle cap in normal-first coordinates,
through a smooth transition with an invertible differential. -/
theorem exists_positiveSurgeryHandleCap_normal_first_overlap
    (A : E →L[ℝ] V K) (hA : ∀ u w, A u ⬝ᵥ A w = ⟪u, w⟫_ℝ) {v : E} (hv : ‖v‖ = 1)
    (e : V J →L[ℝ] PoleOrthogonal v) (he : ∀ x y, ⟪e x, e y⟫_ℝ = x ⬝ᵥ y)
    (a : V I → Matrix I I ℝ) {L : Set (V I)} (hL : IsCompact L)
    (ha : ∀ x ∈ L, positiveSmoothCoordinateMetricAt a x)
    (hCard : Fintype.card (Radial ⊕ (J ⊕ I)) = Fintype.card (K ⊕ I)) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ (c T : ℝ), 0 < c → c ≤ c₀ →
      let g := productCoordinateMetric (fun x : V K => C⁻¹ • torpedoConformalMetric x) (fun y => c • a y)
      let F := surgeryHandleCapMap A v e T
      (∀ z : V (K ⊕ I), firstCoordinateProjection z ∈ closedBall 0 (Real.exp 2) → secondCoordinateProjection z ∈ L →
        positiveSmoothCoordinateMetricAt g z) ∧
      ∀ s ∈ Ioo (-T - 1) (-T), ∀ z : V (I ⊕ J), firstCoordinateProjection z ∈ L →
        let q := collarCoordinatePoint s z
        positiveSmoothCoordinateMetricAt g (F q) ∧ ContDiffAt ℝ ∞ F q ∧
        (∃ D : Collar I J ≃L[ℝ] V (K ⊕ I), HasFDerivAt F (D : Collar I J →L[ℝ] V (K ⊕ I)) q) ∧
        coordinateMetricPullback g F =ᶠ[𝓝 q] collarCoordinateMetric (fun _ =>
          productCoordinateMetric (fun y => c • a y) (conformalCoordinateMetric roundStereographicScale)) := by
  obtain ⟨C, c₀, hC, hc₀, hCap⟩ := exists_positiveSurgeryHandleCap_overlap A hA hv e he a hL ha hCard
  refine ⟨C, c₀, hC, hc₀, ?_⟩
  intro c T hc hSmall
  let g := productCoordinateMetric (fun x : V K => C⁻¹ • torpedoConformalMetric x) (fun y => c • a y)
  let R := coordinateCollarSwap (I := I) (J := J)
  let F := torpedoProductCollarMap A v e 1 (2 + T) (J := I)
  let H : Collar J I → Matrix (Radial ⊕ (J ⊕ I)) (Radial ⊕ (J ⊕ I)) ℝ := collarCoordinateMetric (fun _ =>
    productCoordinateMetric (conformalCoordinateMetric roundStereographicScale) (fun y => c • a y))
  obtain ⟨hPSC, hOverlap⟩ := hCap c T hc hSmall
  refine ⟨hPSC, ?_⟩
  intro s hs z hz
  let q := collarCoordinatePoint s z
  let z' := coordinateReindex (Equiv.sumComm I J) z
  have hR : R q = collarCoordinatePoint s z' := coordinateCollarSwap_point s z
  have hz' : secondCoordinateProjection z' ∈ L := hz
  obtain ⟨hPos, ⟨D, hD⟩, hEq⟩ := hOverlap s hs z' hz'
  rw [← hR] at hPos hD hEq
  have hF (y : Collar J I) : ContDiffAt ℝ ∞ F y := torpedoProductCollarMap_contDiffAt A hv e 1 (2 + T) y
  refine ⟨hPos, (hF (R q)).comp q R.contDiff.contDiffAt, ⟨R.trans D, hD.comp q R.hasFDerivAt⟩, ?_⟩
  have hNear := R.continuous.continuousAt.tendsto.eventually hEq
  filter_upwards [hNear] with y hy
  change coordinateMetricPullback g (F ∘ R) y = _
  rw [coordinateMetricPullback_comp g F R y ((hF (R y)).differentiableAt (by simp)) R.differentiableAt]
  have hValue : coordinateMetricPullback g F (R y) = H (R y) := hy
  have hPull : coordinateMetricPullback (coordinateMetricPullback g F) R y =
      coordinateMetricPullback H R y := by
    let D := coordinateJacobianMatrix R y
    change Dᵀ * coordinateMetricPullback g F (R y) * D = Dᵀ * H (R y) * D
    rw [hValue]
  rw [hPull]
  exact coordinateMetricPullback_collarSwap _ _ y

end

end Uniruledness.AbelianCover
