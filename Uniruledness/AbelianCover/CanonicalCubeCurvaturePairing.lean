import Uniruledness.AbelianCover.CanonicalCubeDeterminantCurvature
import Uniruledness.AbelianCover.KahlerScalarCurvatureIntegral

/-!
# The canonical cube as a reference line for scalar curvature
-/

namespace Uniruledness.AbelianCover

open Matrix MeasureTheory MeasureTheory.Measure
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [Fintype I] [DecidableEq I]

/-- The one-by-one matrix of a real Hermitian line density. -/
def hermitianLineDensityMatrix (q : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ => (q : ℂ)

@[simp]
theorem hermitianLineDensityMatrix_det_re (q : ℝ) :
    (hermitianLineDensityMatrix q).det.re = q := by
  simp [hermitianLineDensityMatrix]

private def hermitianLineFrameMatrix (z : ℂ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ => z

private theorem hermitianLineDensityMatrix_change (q : ℝ) (z : ℂ) :
    (hermitianLineFrameMatrix z)ᴴ * hermitianLineDensityMatrix q * hermitianLineFrameMatrix z =
      hermitianLineDensityMatrix (q * Complex.normSq z) := by
  ext i j
  simp only [hermitianLineFrameMatrix, hermitianLineDensityMatrix, Matrix.mul_apply,
    Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.of_apply]
  calc
    _ = (q : ℂ) * (z * star z) := by ring
    _ = _ := by
      change ↑q * (z * (starRingEnd ℂ) z) = _
      rw [Complex.mul_conj, Complex.ofReal_mul]

/-- The induced density of the third tensor power of the canonical line. -/
def hermitianCanonicalCubeDensity (H : Matrix I I ℂ) : ℝ := (H.det.re⁻¹) ^ 3

/-- The canonical cube frame factor is the inverse cube of the
holomorphic tangent change-of-basis determinant. -/
theorem hermitianCanonicalCubeDensity_change (H P : Matrix I I ℂ) :
    hermitianCanonicalCubeDensity (Pᴴ * H * P) =
      hermitianCanonicalCubeDensity H * Complex.normSq ((P.det⁻¹) ^ 3) := by
  unfold hermitianCanonicalCubeDensity
  rw [hermitianDeterminantDensity_change, map_pow, map_inv₀, _root_.mul_inv_rev, mul_pow]
  exact mul_comm _ _

/-- The logarithmic curvature of the induced canonical-cube line density
is minus three times the tangent determinant curvature. -/
theorem hermitianCanonicalCubeDensity_curvature_eq (H : E → Matrix I I ℂ) (x : E)
    (hH : ContDiffAt ℝ 2 (fun y => (H y).det.re) x) (hPos : 0 < (H x).det.re) :
    hermitianLogDeterminantCurvature (fun y => hermitianLineDensityMatrix (hermitianCanonicalCubeDensity (H y))) x =
      (-3 : ℝ) • hermitianLogDeterminantCurvature H x := by
  simpa only [hermitianLogDeterminantCurvature, hermitianLineDensityMatrix_det_re,
    hermitianCanonicalCubeDensity] using canonicalCubeDeterminantCurvature_eq_neg_three hH hPos

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] [HasContDiffBump E]
  {μ : Measure E} [IsAddHaarMeasure μ]

/-- The scalar integral is the curvature pairing of a reference metric on the
canonical cube, with frame factors given by the inverse cubed determinants. -/
theorem compactHolomorphicChartedSpace_scalarIntegral_eq_canonicalCubeCurvaturePairing
    (k : ℕ) (b : Module.Basis (Fin (2 * k + 2)) ℝ E)
    (H : M → E → Matrix I I ℂ) (q S : M → E → ℝ) (η : M → E → E [⋀^Fin 2]→L[ℝ] ℝ)
    (hH : ∀ i : M, ContDiffOn ℝ 2 (fun y => (H i y).det.re) (chartAt E i).target)
    (hq : ∀ i : M, ContDiffOn ℝ 2 (q i) (chartAt E i).target)
    (hHPos : ∀ i : M, ∀ y ∈ (chartAt E i).target, 0 < (H i y).det.re)
    (hqPos : ∀ i : M, ∀ y ∈ (chartAt E i).target, 0 < q i y)
    (hChange : ∀ i j : M, ∀ x ∈ (chartAt E i).source, x ∈ (chartAt E j).source →
      ∃ P : Matrix I I ℂ, P.det ≠ 0 ∧
        H i (chartAt E i x) = Pᴴ * H j (chartAt E j x) * P ∧
        q i (chartAt E i x) = q j (chartAt E j x) * Complex.normSq ((P.det⁻¹) ^ 3))
    (hSmooth : ∀ i : M, ContDiffOn ℝ ∞ (η i) (chartAt E i).target)
    (hClosed : ∀ i : M, ∀ x ∈ (chartAt E i).target, extDeriv (η i) x = 0)
    (hTrans : ∀ i j : M, ∀ x ∈ ((chartAt E i).symm.trans (chartAt E j)).source,
      ContDiffAt ℂ 2 ((chartAt E i).symm.trans (chartAt E j)) x)
    (hForm : ∀ i j : M, ∀ x ∈ ((chartAt E i).symm.trans (chartAt E j)).source,
      η i x = (η j (((chartAt E i).symm.trans (chartAt E j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((chartAt E i).symm.trans (chartAt E j)) x).restrictScalars ℝ))
    (hWedge : ∀ i : M, ∀ x ∈ (chartAt E i).target,
      (k + 1) • coordinateWedgeTwo ((-1 / 2 : ℝ) • hermitianLogDeterminantCurvature (H i) x)
        (coordinateTwoFormPower (η i x) k) =
        (S i x / 2) • coordinateTwoFormPower (η i x) (k + 1)) :
    ∃ t : Finset M, ∃ p : t → M → ℝ,
      (∀ i y, 0 ≤ p i y) ∧ (∀ y, ∑ i : t, p i y = 1) ∧
      (∀ i : t, tsupport (p i) ⊆ (chartAt E (i : M)).source) ∧
      (∀ i j : t, ContDiffOn ℝ 1 (fun x => p j ((chartAt E (i : M)).symm x))
        (chartAt E (i : M)).target) ∧
      (∑ i : t, ∫ x in (chartAt E (i : M)).target, p i ((chartAt E (i : M)).symm x) *
        ((S i x / 2) * coordinateTwoFormPower (η i x) (k + 1) b / ((k + 1).factorial : ℝ)) ∂μ) =
        (1 / (6 * (k.factorial : ℝ))) *
          ∑ i : t, ∫ x in (chartAt E (i : M)).target, p i ((chartAt E (i : M)).symm x) *
            coordinateWedgeTwo (extDeriv (complexPotentialOneForm (fun y => Real.log (q i y))) x)
              (coordinateTwoFormPower (η i x) k) b ∂μ := by
  let C (i : M) (x : E) := hermitianLineDensityMatrix (hermitianCanonicalCubeDensity (H i x))
  let G (i : M) (x : E) := hermitianLineDensityMatrix (q i x)
  have hC (i : M) : ContDiffOn ℝ 2 (fun x => (C i x).det.re) (chartAt E i).target := by
    simpa only [C, hermitianLineDensityMatrix_det_re, hermitianCanonicalCubeDensity, Pi.inv_apply] using
      ((hH i).inv (fun x hx => (hHPos i x hx).ne')).pow 3
  have hCPos (i : M) (x : E) (hx : x ∈ (chartAt E i).target) : 0 < (C i x).det.re := by
    simpa only [C, hermitianLineDensityMatrix_det_re, hermitianCanonicalCubeDensity] using
      pow_pos (inv_pos.mpr (hHPos i x hx)) 3
  have hCG (i j : M) (x : M) (hi : x ∈ (chartAt E i).source) (hj : x ∈ (chartAt E j).source) :
      ∃ P : Matrix (Fin 1) (Fin 1) ℂ, P.det ≠ 0 ∧
        C i (chartAt E i x) = Pᴴ * C j (chartAt E j x) * P ∧
        G i (chartAt E i x) = Pᴴ * G j (chartAt E j x) * P := by
    obtain ⟨P, hP, hPC, hPG⟩ := hChange i j x hi hj
    let z := (P.det⁻¹) ^ 3
    refine ⟨hermitianLineFrameMatrix z, ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_one]
      exact pow_ne_zero 3 (inv_ne_zero hP)
    · dsimp only [C]
      rw [hPC, hermitianCanonicalCubeDensity_change, hermitianLineDensityMatrix_change]
    · dsimp only [G]
      rw [hPG, hermitianLineDensityMatrix_change]
  have hCWedge (i : M) (x : E) (hx : x ∈ (chartAt E i).target) :
      (k + 1) • coordinateWedgeTwo ((-1 / 2 : ℝ) • hermitianLogDeterminantCurvature (C i) x)
        (coordinateTwoFormPower (η i x) k) =
        ((-3 * S i x) / 2) • coordinateTwoFormPower (η i x) (k + 1) := by
    have hCurv := hermitianCanonicalCubeDensity_curvature_eq (H i) x
      ((hH i).contDiffAt ((chartAt E i).open_target.mem_nhds hx)) (hHPos i x hx)
    change hermitianLogDeterminantCurvature (C i) x = _ at hCurv
    rw [hCurv]
    let L := coordinateWedgeTwoLinearLeft (coordinateTwoFormPower (η i x) k)
    change (k + 1) • L ((-1 / 2 : ℝ) • ((-3 : ℝ) • hermitianLogDeterminantCurvature (H i) x)) = _
    rw [smul_comm (-1 / 2 : ℝ) (-3 : ℝ), map_smul, smul_comm (k + 1) (-3 : ℝ)]
    change (-3 : ℝ) • ((k + 1) • coordinateWedgeTwo ((-1 / 2 : ℝ) •
      hermitianLogDeterminantCurvature (H i) x) (coordinateTwoFormPower (η i x) k)) = _
    rw [hWedge i x hx, smul_smul]
    congr 1
    ring
  obtain ⟨t, p, hpNonneg, hpOne, hpSupp, hpSmooth, hEq⟩ :=
    compactHolomorphicChartedSpace_scalarIntegral_eq_referenceCurvaturePairing (μ := μ) k b C G η
      (fun i x => -3 * S i x) hC
      (fun i => by simpa only [G, hermitianLineDensityMatrix_det_re] using hq i)
      hCPos (fun i x hx => by simpa only [G, hermitianLineDensityMatrix_det_re] using hqPos i x hx)
      hCG hSmooth hClosed hTrans hForm hCWedge
  refine ⟨t, p, hpNonneg, hpOne, hpSupp, hpSmooth, ?_⟩
  let c (i : t) := chartAt E (i : M)
  let f (i : t) (x : E) := p i ((c i).symm x) *
    ((S i x / 2) * coordinateTwoFormPower (η i x) (k + 1) b / ((k + 1).factorial : ℝ))
  let f₃ (i : t) (x : E) := p i ((c i).symm x) *
    (((-3 * S i x) / 2) * coordinateTwoFormPower (η i x) (k + 1) b / ((k + 1).factorial : ℝ))
  have hThree : (-3 : ℝ) * (∑ i : t, ∫ x in (c i).target, f i x ∂μ) =
      ∑ i : t, ∫ x in (c i).target, f₃ i x ∂μ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← integral_const_mul]
    apply setIntegral_congr_fun (c i).open_target.measurableSet
    intro x _
    dsimp only [f, f₃]
    ring
  change (∑ i : t, ∫ x in (c i).target, f₃ i x ∂μ) = _ at hEq
  rw [← hThree] at hEq
  have hCurv (i : t) : hermitianLogDeterminantCurvature (G i) =
      extDeriv (complexPotentialOneForm (fun y => Real.log (q i y))) := by
    simp only [hermitianLogDeterminantCurvature, G, hermitianLineDensityMatrix_det_re]
  simp only [hCurv] at hEq
  change (∑ i : t, ∫ x in (c i).target, f i x ∂μ) = _
  linear_combination (-1 / 3 : ℝ) * hEq

end

end Uniruledness.AbelianCover
