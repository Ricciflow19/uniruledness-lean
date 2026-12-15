import Uniruledness.AbelianCover.PositiveTorpedoCollarOverlap
import Uniruledness.AbelianCover.SmallPositiveProductFactor

/-! A cap on the handle side: the thin sphere is the positive factor. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Metric Set
open scoped ContDiff InnerProductSpace Topology

noncomputable section

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev V (I : Type*) := I → ℝ
private abbrev Radial := PUnit.{1}
private abbrev PoleOrthogonal (v : E) := (ℝ ∙ v)ᗮ

private theorem positiveSmoothCoordinateMetricAt_product_swap
    (g : V I → Matrix I I ℝ) (h : V K → Matrix K K ℝ) (z : V (K ⊕ I))
    (hgPD : (g (secondCoordinateProjection z)).PosDef)
    (hhPD : (h (firstCoordinateProjection z)).PosDef)
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun x => g x i j) (secondCoordinateProjection z))
    (hh : ∀ i j, ContDiffAt ℝ ∞ (fun x => h x i j) (firstCoordinateProjection z))
    (hPos : positiveSmoothCoordinateMetricAt (productCoordinateMetric g h)
      (Sum.elim (secondCoordinateProjection z) (firstCoordinateProjection z))) :
    positiveSmoothCoordinateMetricAt (productCoordinateMetric h g) z := by
  let q : V (I ⊕ K) := Sum.elim (secondCoordinateProjection z) (firstCoordinateProjection z)
  have hq₁ : firstCoordinateProjection q = secondCoordinateProjection z := rfl
  have hq₂ : secondCoordinateProjection q = firstCoordinateProjection z := rfl
  have hG := (Matrix.isUnit_iff_isUnit_det _).mp hgPD.isUnit
  have hH := (Matrix.isUnit_iff_isUnit_det _).mp hhPD.isUnit
  have hA (i j : I) := (hg i j).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have hB (i j : K) := (hh i j).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have hSc := hPos.2.2
  change 0 < coordinateScalarCurvature (productCoordinateMetric g h) (coordinateChristoffel (productCoordinateMetric g h)) q at hSc
  rw [coordinateScalarCurvature_product_of_contDiffAt g h q
    (by rw [hq₁]; exact hA) (by rw [hq₂]; exact hB) (hq₁.symm ▸ hG) (hq₂.symm ▸ hH), hq₁, hq₂] at hSc
  refine ⟨productCoordinateMetric_posDef h g z hhPD hgPD, productCoordinateMetric_contDiffAt h g z ∞ hh hg, ?_⟩
  rw [coordinateScalarCurvature_product_of_contDiffAt h g z hB hA hH hG, add_comm]
  exact hSc

set_option maxHeartbeats 2000000 in
/-- For a disk capping the surgery sphere, the disk metric stays at
unit boundary scale. The small normal-sphere factor supplies the
positive scalar curvature throughout the compact handle cap.
The overlap is ordered as radial, base sphere, normal sphere. -/
theorem exists_positiveSurgeryHandleCap_overlap
    (A : E →L[ℝ] V K) (hA : ∀ u w, A u ⬝ᵥ A w = ⟪u, w⟫_ℝ) {v : E} (hv : ‖v‖ = 1)
    (e : V J →L[ℝ] PoleOrthogonal v) (he : ∀ x y, ⟪e x, e y⟫_ℝ = x ⬝ᵥ y)
    (a : V I → Matrix I I ℝ) {L : Set (V I)} (hL : IsCompact L)
    (ha : ∀ x ∈ L, positiveSmoothCoordinateMetricAt a x)
    (hCard : Fintype.card (Radial ⊕ (J ⊕ I)) = Fintype.card (K ⊕ I)) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ (c T : ℝ), 0 < c → c ≤ c₀ →
      let g := productCoordinateMetric (fun x : V K => C⁻¹ • torpedoConformalMetric x) (fun y => c • a y)
      let F := torpedoProductCollarMap A v e 1 (2 + T)
      (∀ z : V (K ⊕ I), firstCoordinateProjection z ∈ closedBall 0 (Real.exp 2) → secondCoordinateProjection z ∈ L →
        positiveSmoothCoordinateMetricAt g z) ∧
      ∀ s ∈ Ioo (-T - 1) (-T), ∀ z : V (J ⊕ I), secondCoordinateProjection z ∈ L →
        let q := collarCoordinatePoint s z
        positiveSmoothCoordinateMetricAt g (F q) ∧
        (∃ D : V (Radial ⊕ (J ⊕ I)) ≃L[ℝ] V (K ⊕ I),
          HasFDerivAt F (D : V (Radial ⊕ (J ⊕ I)) →L[ℝ] V (K ⊕ I)) q) ∧
        coordinateMetricPullback g F =ᶠ[𝓝 q] collarCoordinateMetric (fun _ =>
          productCoordinateMetric (conformalCoordinateMetric roundStereographicScale) (fun y => c • a y)) := by
  obtain ⟨C, hC, hChart⟩ := exists_torpedoProductCollar_pullback (J := I) A hA hv e he
  let cap (x : V K) := C⁻¹ • torpedoConformalMetric x
  have hCInv : 0 < C⁻¹ := inv_pos.mpr hC
  have hCapPD (x : V K) : (cap x).PosDef := (torpedoConformalMetric_posDef x).smul hCInv
  have hCapReg (x : V K) (i j : K) : ContDiffAt ℝ ∞ (fun y => cap y i j) x :=
    contDiffAt_const.mul (torpedoConformalMetric_contDiff i j).contDiffAt
  obtain ⟨c₀, hc₀, hPSC⟩ := coordinateProductMetric_family_exists_small_positive_factor a (fun _ : ℝ => cap)
    hL ((isCompact_singleton (x := (0 : ℝ))).prod (isCompact_closedBall (0 : V K) (Real.exp 2))) ha
    (fun p _ => hCapPD p.2) (fun p _ i j => (hCapReg p.2 i j).comp p contDiffAt_snd)
  refine ⟨C, c₀, hC, hc₀, ?_⟩
  intro c T hc hSmall
  let b (x : V I) := c • a x
  let g := productCoordinateMetric cap b
  let F := torpedoProductCollarMap A v e 1 (2 + T) (J := I)
  have hBPD (y : V I) (hy : y ∈ L) : (b y).PosDef := (ha y hy).1.smul hc
  have hBReg (y : V I) (hy : y ∈ L) (i j : I) : ContDiffAt ℝ ∞ (fun x => b x i j) y :=
    contDiffAt_const.mul ((ha y hy).2.1 i j)
  have hMetric (z : V (K ⊕ I)) (hx : firstCoordinateProjection z ∈ closedBall 0 (Real.exp 2))
      (hy : secondCoordinateProjection z ∈ L) : positiveSmoothCoordinateMetricAt g z := by
    let q : V (I ⊕ K) := Sum.elim (secondCoordinateProjection z) (firstCoordinateProjection z)
    have hq : (0, secondCoordinateProjection q) ∈ ({0} : Set ℝ) ×ˢ closedBall (0 : V K) (Real.exp 2) :=
      ⟨mem_singleton 0, hx⟩
    exact positiveSmoothCoordinateMetricAt_product_swap b cap z (hBPD _ hy) (hCapPD _)
      (hBReg _ hy) (hCapReg _) (hPSC c hc hSmall 0 q hy hq).1
  refine ⟨hMetric, ?_⟩
  intro s hs z hz
  let q := collarCoordinatePoint s z
  have hTime : 0 < (collarCoordinateComponents q).1 / 1 + (2 + T) := by
    change 0 < s / 1 + (2 + T)
    linarith [hs.1]
  have hUpper : s / 1 + (2 + T) ≤ 2 := by linarith [hs.2]
  have hChart' (x : V (Radial ⊕ (J ⊕ I))) (hx : 0 < (collarCoordinateComponents x).1 / 1 + (2 + T)) :
      coordinateMetricPullback g F x = collarCoordinateMetric (fun _ =>
        productCoordinateMetric (conformalCoordinateMetric roundStereographicScale) b) x := by
    simpa only [one_pow, one_div, one_smul] using hChart b 1 (2 + T) zero_lt_one x hx
  have hEq₁ : coordinateMetricPullback (productCoordinateMetric (fun x => (1 ^ 2 / C) • torpedoConformalMetric x) b)
      F q = collarCoordinateMetric (fun _ => productCoordinateMetric
        (fun x => (1 : ℝ) ^ 2 • conformalCoordinateMetric roundStereographicScale x) b) q :=
    hChart b 1 (2 + T) zero_lt_one q hTime
  refine ⟨hMetric (F q) (torpedoProductCollarMap_mem_bounded_normal A hA hv e 1 (2 + T) s z hUpper)
      (by
        change secondCoordinateProjection (torpedoProductCollarMap A v e 1 (2 + T) (collarCoordinatePoint s z)) ∈ L
        rwa [torpedoProductCollarMap_second]),
    torpedoProductCollar_hasFDerivAt_equiv A hv e b 1 (2 + T) C zero_lt_one hCard q (hBPD _ hz) hEq₁, ?_⟩
  have hCont : Continuous (fun w : V (Radial ⊕ (J ⊕ I)) => (collarCoordinateComponents w).1 / 1 + (2 + T)) :=
    ((continuous_fst.comp (collarCoordinateComponents (I := J ⊕ I)).continuous).div_const _).add continuous_const
  have hMem : (collarCoordinateComponents q).1 / 1 + (2 + T) ∈ Ioi (0 : ℝ) := hTime
  exact (hCont.continuousAt.eventually (isOpen_Ioi.eventually_mem hMem)).mono hChart'

end

end Uniruledness.AbelianCover
