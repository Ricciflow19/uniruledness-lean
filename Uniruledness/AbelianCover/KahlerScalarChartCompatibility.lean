import Uniruledness.AbelianCover.KahlerMetricFrameChange
import Uniruledness.AbelianCover.KahlerMetricVolumeWedge
import Uniruledness.AbelianCover.PositiveHermitianDeterminant

/-!
# Compatibility of the Kähler scalar density under changes of charts
-/

namespace Uniruledness.AbelianCover

open Filter Matrix ContinuousAlternatingMap
open scoped ContDiff ComplexOrder Matrix Matrix.Norms.Elementwise Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "V" => I → ℂ
local notation "Mat" => Matrix I I ℂ
local notation "TwoForm" => V [⋀^Fin 2]→L[ℝ] ℝ

private theorem complexChartTransitionMatrix_entry_analyticAt {T : V → V} {x : V}
    (hT : AnalyticAt ℂ T x) (i j : I) :
    AnalyticAt ℂ (fun y => complexChartTransitionMatrix T y i j) x := by
  let L := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℂ V (Pi.single j 1 : V))
  simp only [complexChartTransitionMatrix, LinearMap.toMatrix'_apply]
  change AnalyticAt ℂ (L ∘ fderiv ℂ T) x
  exact (L.analyticAt (fderiv ℂ T x)).comp hT.fderiv

/-- The determinant curvature of compatible Hermitian metrics pulls back
under a holomorphic chart transition. -/
theorem hermitianChartDeterminantCurvature_pullback {X : Type*} [TopologicalSpace X]
    (c d : OpenPartialHomeomorph X V) (H G : V → Mat) (η ζ : V → TwoForm) (x : V)
    (hx : x ∈ (c.symm.trans d).source)
    (hT : ∀ y ∈ (c.symm.trans d).source, AnalyticAt ℂ (c.symm.trans d) y)
    (hInv : ∀ y ∈ (d.symm.trans c).source, AnalyticAt ℂ (d.symm.trans c) y)
    (hG : ContDiffOn ℝ 2 G d.target) (hGPos : ∀ y ∈ d.target, (G y).PosDef)
    (hη : ∀ y ∈ c.target, ∀ i j : I, ∀ a b : ℂ,
      η y ![Pi.single i a, Pi.single j b] = (star a * H y i j * b).im)
    (hζ : ∀ y ∈ d.target, ∀ i j : I, ∀ a b : ℂ,
      ζ y ![Pi.single i a, Pi.single j b] = (star a * G y i j * b).im)
    (hPull : ∀ y ∈ (c.symm.trans d).source,
      η y = (ζ ((c.symm.trans d) y)).compContinuousLinearMap
        ((fderiv ℂ (c.symm.trans d) y).restrictScalars ℝ)) :
    hermitianLogDeterminantCurvature H x =
      (hermitianLogDeterminantCurvature G ((c.symm.trans d) x)).compContinuousLinearMap
        ((fderiv ℂ (c.symm.trans d) x).restrictScalars ℝ) := by
  let T := c.symm.trans d
  let A := complexChartTransitionMatrix T
  have hReverse (y : V) (hy : y ∈ T.source) : T y ∈ (d.symm.trans c).source :=
    T.map_source hy
  have hMat (y : V) (hy : y ∈ T.source) :
      H y = (A y)ᴴ * G (T y) * A y := by
    have hIn : y ∈ c.target ∧ c.symm y ∈ d.source := hy
    let z := c.symm y
    have hC : z ∈ c.source := c.map_target hIn.1
    have hD : z ∈ d.source := hIn.2
    have hCy : c z = y := c.right_inv hIn.1
    have hDy : d z = T y := rfl
    have hMetric := hermitianChartTransition_congruence c d H G η ζ z hC hD
      (by rw [hCy]; exact (hT y hy).differentiableAt)
      (by rw [hDy]; exact (hInv (T y) (hReverse y hy)).differentiableAt)
      (hη _ (c.map_source hC)) (hζ _ (d.map_source hD))
      (by rw [hCy, hDy]; exact hPull y hy)
    simpa only [hCy, hDy] using hMetric.2
  have hDy : T x ∈ d.target := (T.map_source hx).1
  have hDet : ContDiffAt ℝ 2 (fun y => (G y).det.re) (T x) :=
    matrixDet_re_contDiffAt (fun i j => matrixEntry_contDiffAt i j
      (hG.contDiffAt (d.open_target.mem_nhds hDy)))
  have hA := complexChartTransitionMatrix_det_ne_zero T x hx (hT x hx).differentiableAt
    (hInv (T x) (hReverse x hx)).differentiableAt
  have hCurv := hermitianDeterminantCurvature_holomorphic_chart_change
    (u := (T : V → V)) (A := A) (hT x hx) hDet (positiveHermitianDeterminant_re_pos (hGPos _ hDy))
    (complexChartTransitionMatrix_entry_analyticAt (hT x hx)) hA
    ((T.open_source.eventually_mem hx).mono hMat)
  rw [(hT x hx).differentiableAt.hasFDerivAt.restrictScalars ℝ |>.fderiv] at hCurv
  exact hCurv

/-- Scalar coefficients agree across a chart transition when the Kähler
form and determinant curvature pull back and the top wedge is nonzero. -/
theorem kahlerScalarCoefficient_eq_of_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (A : E →L[ℝ] E) (η ζ D K : E [⋀^Fin 2]→L[ℝ] ℝ) (s t : ℝ)
    (hη : η = ζ.compContinuousLinearMap A) (hD : D = K.compContinuousLinearMap A)
    (hTop : coordinateTwoFormPower η (k + 1) ≠ 0)
    (hLeft : (k + 1) • coordinateWedgeTwo ((-1 / 2 : ℝ) • D) (coordinateTwoFormPower η k) =
      (s / 2) • coordinateTwoFormPower η (k + 1))
    (hRight : (k + 1) • coordinateWedgeTwo ((-1 / 2 : ℝ) • K) (coordinateTwoFormPower ζ k) =
      (t / 2) • coordinateTwoFormPower ζ (k + 1)) : s = t := by
  let P (m : ℕ) : (E [⋀^Fin m]→L[ℝ] ℝ) →ₗ[ℝ] E [⋀^Fin m]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapₗ A
  have hPow (m : ℕ) : P (2 * m) (coordinateTwoFormPower ζ m) = coordinateTwoFormPower η m := by
    change (coordinateTwoFormPower ζ m).compContinuousLinearMap A = _
    rw [← coordinateTwoFormPower_pullback, ← hη]
  have hTwo : P 2 ((-1 / 2 : ℝ) • K) = (-1 / 2 : ℝ) • D := by
    rw [map_smul]
    exact congrArg ((-1 / 2 : ℝ) • ·) hD.symm
  have hWedge : P (2 * k + 2) (coordinateWedgeTwo ((-1 / 2 : ℝ) • K) (coordinateTwoFormPower ζ k)) =
      coordinateWedgeTwo ((-1 / 2 : ℝ) • D) (coordinateTwoFormPower η k) := by
    change (coordinateWedgeTwo ((-1 / 2 : ℝ) • K) (coordinateTwoFormPower ζ k)).compContinuousLinearMap A = _
    rw [← coordinateWedgeTwo_pullback]
    change coordinateWedgeTwo (P 2 ((-1 / 2 : ℝ) • K)) (P (2 * k) (coordinateTwoFormPower ζ k)) = _
    rw [hTwo, hPow]
  have h := congrArg (P (2 * k + 2)) hRight
  rw [map_nsmul, map_smul, hWedge, hPow (k + 1)] at h
  exact kahlerScalarWedge_coefficient_unique η hTop (hLeft.symm.trans h)

/-- The scalar solving the wedge formula is continuous when its paired
densities are continuous and the top wedge is nowhere zero. -/
theorem kahlerScalarCoefficient_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {U : Set E} (hU : IsOpen U) (η D : E → E [⋀^Fin 2]→L[ℝ] ℝ) (S : E → ℝ)
    (hD : ContinuousOn D U)
    (hPow : ContinuousOn (fun x => coordinateTwoFormPower (η x) k) U)
    (hVol : ContinuousOn (fun x => coordinateTwoFormPower (η x) (k + 1)) U)
    (hTop : ∀ x ∈ U, coordinateTwoFormPower (η x) (k + 1) ≠ 0)
    (hWedge : ∀ x ∈ U, (k + 1) • coordinateWedgeTwo ((-1 / 2 : ℝ) • D x)
        (coordinateTwoFormPower (η x) k) = (S x / 2) • coordinateTwoFormPower (η x) (k + 1)) :
    ContinuousOn S U := by
  intro x hx
  obtain ⟨v, hv⟩ : ∃ v : Fin (2 * k + 2) → E, coordinateTwoFormPower (η x) (k + 1) v ≠ 0 := by
    by_contra! h
    apply hTop x hx
    ext v
    exact h v
  let Vc (y : E) := coordinateTwoFormPower (η y) (k + 1) v
  let Pc (y : E) := coordinateWedgeTwo (D y) (coordinateTwoFormPower (η y) k) v
  have hVcont : ContinuousOn Vc U := (ContinuousAlternatingMap.apply ℝ E ℝ v).continuous.comp_continuousOn hVol
  have hVc : ContinuousAt Vc x := hVcont.continuousAt (hU.mem_nhds hx)
  have hPc : ContinuousAt Pc x :=
    (coordinateWedgeTwo_apply_continuousOn hD hPow v).continuousAt (hU.mem_nhds hx)
  have hOpen : IsOpen {t : ℝ | t ≠ 0} := isOpen_ne
  have hNear : ∀ᶠ y in 𝓝 x, Vc y ≠ 0 := hVc.eventually (hOpen.eventually_mem hv)
  have hEq : S =ᶠ[𝓝 x] fun y => -((k + 1 : ℕ) : ℝ) * Pc y / Vc y := by
    filter_upwards [hU.eventually_mem hx, hNear] with y hy hVy
    have h := hWedge y hy
    let L := coordinateWedgeTwoLinearLeft (coordinateTwoFormPower (η y) k)
    change (k + 1) • L ((-1 / 2 : ℝ) • D y) = _ at h
    have hEval := congrArg (ContinuousAlternatingMap.apply ℝ E ℝ v) h
    simp only [map_nsmul, map_smul, nsmul_eq_mul, smul_eq_mul] at hEval
    change ((k + 1 : ℕ) : ℝ) * (-1 / 2 * Pc y) = S y / 2 * Vc y at hEval
    exact (eq_div_iff hVy).mpr (by linear_combination (-2 : ℝ) * hEval)
  exact (((continuousAt_const.mul hPc).div hVc hv).congr_of_eventuallyEq hEq).continuousWithinAt

/-- The coordinate scalar coefficients of a Kähler metric give a unique
continuous real Ricci trace on the underlying space. -/
theorem existsUnique_continuousKahlerScalar {X A : Type*} [TopologicalSpace X]
    (k : ℕ) (hDim : Fintype.card I = k + 1) (c : A → OpenPartialHomeomorph X V)
    (H : A → V → Mat) (η : A → V → TwoForm) (S : A → V → ℝ)
    (hCover : ∀ x, ∃ i, x ∈ (c i).source)
    (hH : ∀ i, ContDiffOn ℝ 2 (H i) (c i).target)
    (hPos : ∀ i x, x ∈ (c i).target → (H i x).PosDef)
    (hSmooth : ∀ i, ContDiffOn ℝ ∞ (η i) (c i).target)
    (hClosed : ∀ i, ∀ x ∈ (c i).target, extDeriv (η i) x = 0)
    (hAssoc : ∀ i, ∀ x ∈ (c i).target, ∀ j l : I, ∀ a b : ℂ,
      η i x ![Pi.single j a, Pi.single l b] = (star a * H i x j l * b).im)
    (hTrans : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    (hForm : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source,
      η i x = (η j (((c i).symm.trans (c j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((c i).symm.trans (c j)) x).restrictScalars ℝ))
    (hWedge : ∀ i, ∀ x ∈ (c i).target,
      (k + 1) • coordinateWedgeTwo ((-1 / 2 : ℝ) • hermitianLogDeterminantCurvature (H i) x)
        (coordinateTwoFormPower (η i x) k) = (S i x / 2) • coordinateTwoFormPower (η i x) (k + 1)) :
    ∃! s : C(X, ℝ), ∀ i x, x ∈ (c i).source → s x = S i (c i x) := by
  have hTop (i : A) (x : V) (hx : x ∈ (c i).target) : coordinateTwoFormPower (η i x) (k + 1) ≠ 0 :=
    hermitianCoordinateTopWedge_ne_zero (k + 1) hDim (H i x) (η i x) (hPos i x hx) (hAssoc i x hx)
  apply existsUnique_continuousChartFunction c S hCover
  · intro i
    have hDet : ContDiffOn ℝ 2 (fun x => (H i x).det.re) (c i).target := by
      refine (c i).open_target.contDiffOn_iff.mpr fun x hx => matrixDet_re_contDiffAt ?_
      exact fun j l => matrixEntry_contDiffAt j l ((hH i).contDiffAt ((c i).open_target.mem_nhds hx))
    have hPower (r : ℕ) := (coordinateTwoFormPower_smooth_closed_of_closed (c i).open_target
      (η i) (hSmooth i) (hClosed i) r).1.continuousOn
    exact kahlerScalarCoefficient_continuousOn k (c i).open_target (η i) _ (S i)
      (hermitianLogDeterminantCurvature_continuousOn (c i).open_target (H i) hDet
        (fun x hx => positiveHermitianDeterminant_re_pos (hPos i x hx)))
      (hPower k) (hPower (k + 1)) (hTop i) (hWedge i)
  · intro i j x hi hj
    let T := (c i).symm.trans (c j)
    let y := c i x
    have hy : y ∈ T.source := by
      change c i x ∈ (c i).target ∧ (c i).symm (c i x) ∈ (c j).source
      exact ⟨(c i).map_source hi, ((c i).left_inv hi).symm ▸ hj⟩
    have hEval : T y = c j x := by
      change c j ((c i).symm (c i x)) = _
      rw [(c i).left_inv hi]
    have hDy : T y ∈ (c j).target := (T.map_source hy).1
    have hD := hermitianChartDeterminantCurvature_pullback (c i) (c j) (H i) (H j) (η i) (η j) y hy
      (hTrans i j) (hTrans j i) (hH j) (hPos j) (hAssoc i) (hAssoc j) (hForm i j)
    rw [← hEval]
    exact kahlerScalarCoefficient_eq_of_pullback k ((fderiv ℂ T y).restrictScalars ℝ) (η i y)
      (η j (T y)) _ _ (S i y) (S j (T y)) (hForm i j y hy) hD
      (hTop i y hy.1) (hWedge i y hy.1) (hWedge j (T y) hDy)

end

end Uniruledness.AbelianCover
