import Uniruledness.AbelianCover.KahlerScalarIntegralPartition
import Uniruledness.AbelianCover.NormalizationKahlerScalarIntegral

/-!
# The canonical-cube scalar formula for any normalization chart partition
-/

namespace Uniruledness.AbelianCover

open Matrix MeasureTheory MeasureTheory.Measure
open scoped BigOperators ComplexOrder ContDiff LinearAlgebra.Projectivization Manifold
  Matrix.Norms.Elementwise Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance normalizationPartition_projectiveHausdorff (I : Type) [Fintype I] :
    T2Space (ℙ ℂ (I → ℂ)) := Uniruledness.AppendixA.complexProjectivization_t2Space I

local instance normalizationPartition_charted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

local instance normalizationPartition_realAnalytic : IsManifold (𝓘(ℝ, V)) ω Z :=
  normalizationComplexPoints_isRealManifold

local instance normalizationPartition_realSmooth : IsManifold (𝓘(ℝ, V)) ∞ Z :=
  IsManifold.of_le (n := ω) le_top

/-- The reference canonical-cube curvature agrees on the overlaps of
the normalization's analytic charts. -/
theorem normalizationComplexPoints_canonicalCubeReferenceCurvature_pullback
    (q : Z → V → ℝ)
    (hq : ∀ i : Z, ContDiffOn ℝ 2 (q i) (chartAt V i).target)
    (hqPos : ∀ i : Z, ∀ y ∈ (chartAt V i).target, 0 < q i y)
    (hqFrame : ∀ i j : Z, ∀ x ∈ (chartAt V i).source, x ∈ (chartAt V j).source →
      q i (chartAt V i x) = q j (chartAt V j x) *
        Complex.normSq (((complexChartTransitionMatrix
          ((chartAt V i).symm.trans (chartAt V j)) (chartAt V i x)).det⁻¹) ^ 3))
    (i j : Z) (x : V) (hx : x ∈ ((chartAt V i).symm.trans (chartAt V j)).source) :
    extDeriv (complexPotentialOneForm (fun y => Real.log (q i y))) x =
      (extDeriv (complexPotentialOneForm (fun y => Real.log (q j y)))
        (((chartAt V i).symm.trans (chartAt V j)) x)).compContinuousLinearMap
          ((fderiv ℂ ((chartAt V i).symm.trans (chartAt V j)) x).restrictScalars ℝ) := by
  let c (i : Z) := chartAt V i
  let T := (c i).symm.trans (c j)
  have hT := normalizationComplexPoints_chartTransition_analyticAt i j x hx
  have hInv := normalizationComplexPoints_chartTransition_analyticAt j i (T x) (T.map_source hx)
  have hDet := complexChartTransitionMatrix_det_ne_zero T x hx hT.differentiableAt hInv.differentiableAt
  have hTgt : T x ∈ (c j).target := (T.map_source hx).1
  apply canonicalCubeReferenceCurvature_pullback (q i) (q j) hT hDet
    ((hq j).contDiffAt ((c j).open_target.mem_nhds hTgt)) (hqPos j _ hTgt)
  filter_upwards [T.open_source.eventually_mem hx] with y hy
  have hIn : y ∈ (c i).target ∧ (c i).symm y ∈ (c j).source := hy
  have h := hqFrame i j ((c i).symm y) ((c i).map_target hIn.1) hIn.2
  rwa [(c i).right_inv hIn.1] at h

/-- The continuous scalar coefficient and the canonical-cube curvature
have the same normalized integral formula for every smooth chart partition. -/
theorem normalizationComplexPoints_exists_globalScalarIntegral_eq_canonicalCubeCurvaturePairing_for_partition
    (b : Module.Basis (Fin 6) ℝ V)
    (H : Z → V → Matrix (Fin 3) (Fin 3) ℂ) (q : Z → V → ℝ)
    (η : Z → V → V [⋀^Fin 2]→L[ℝ] ℝ)
    {μ : Measure V} [IsAddHaarMeasure μ]
    (t : Finset Z) (p : t → Z → ℝ)
    (hpOne : ∀ x, ∑ i : t, p i x = 1)
    (hpSupp : ∀ i : t, tsupport (p i) ⊆ (chartAt V (i : Z)).source)
    (hpSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => p j ((chartAt V (i : Z)).symm x))
      (chartAt V (i : Z)).target)
    (hH : ∀ i : Z, ContDiffOn ℝ 2 (H i) (chartAt V i).target)
    (hq : ∀ i : Z, ContDiffOn ℝ 2 (q i) (chartAt V i).target)
    (hHPos : ∀ i : Z, ∀ y ∈ (chartAt V i).target, (H i y).PosDef)
    (hqPos : ∀ i : Z, ∀ y ∈ (chartAt V i).target, 0 < q i y)
    (hqFrame : ∀ i j : Z, ∀ x ∈ (chartAt V i).source, x ∈ (chartAt V j).source →
      q i (chartAt V i x) = q j (chartAt V j x) *
        Complex.normSq (((complexChartTransitionMatrix
          ((chartAt V i).symm.trans (chartAt V j)) (chartAt V i x)).det⁻¹) ^ 3))
    (hSmooth : ∀ i : Z, ContDiffOn ℝ ∞ (η i) (chartAt V i).target)
    (hClosed : ∀ i : Z, ∀ x ∈ (chartAt V i).target, extDeriv (η i) x = 0)
    (hAssoc : ∀ i : Z, ∀ x ∈ (chartAt V i).target, ∀ j l : Fin 3, ∀ a d : ℂ,
      η i x ![Pi.single j a, Pi.single l d] = (star a * H i x j l * d).im)
    (hForm : ∀ i j : Z, ∀ x ∈ ((chartAt V i).symm.trans (chartAt V j)).source,
      η i x = (η j (((chartAt V i).symm.trans (chartAt V j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((chartAt V i).symm.trans (chartAt V j)) x).restrictScalars ℝ)) :
    ∃ s : C(Z, ℝ),
      (∀ i x, x ∈ (chartAt V i).target →
        (2 + 1 : ℕ) • coordinateWedgeTwo ((-1 / 2 : ℝ) • hermitianLogDeterminantCurvature (H i) x)
          (coordinateTwoFormPower (η i x) 2) = (s ((chartAt V (i : Z)).symm x) / 2) • coordinateTwoFormPower (η i x) 3) ∧
        (∑ i : t, ∫ x in (chartAt V (i : Z)).target, p i ((chartAt V (i : Z)).symm x) *
          ((s ((chartAt V (i : Z)).symm x) / 2) * coordinateTwoFormPower (η i x) 3 b / (Nat.factorial 3 : ℝ)) ∂μ) =
          (1 / 12 : ℝ) *
            ∑ i : t, ∫ x in (chartAt V (i : Z)).target, p i ((chartAt V (i : Z)).symm x) *
              coordinateWedgeTwo (extDeriv (complexPotentialOneForm (fun y => Real.log (q i y))) x)
                (coordinateTwoFormPower (η i x) 2) b ∂μ := by
  let D (i : Z) := extDeriv (complexPotentialOneForm (fun y => Real.log (q i y)))
  obtain ⟨s, hs, u, w, _, hwOne, hwSupp, hwSmooth, hEq⟩ :=
    normalizationComplexPoints_exists_globalScalarIntegral_eq_canonicalCubeCurvaturePairing
      b H q η (μ := μ) hH hq hHPos hqPos hqFrame hSmooth hClosed hAssoc hForm
  refine ⟨s, hs, ?_⟩
  have hTrans (i j : Z) (x : V) (hx : x ∈ ((chartAt V i).symm.trans (chartAt V j)).source) :=
    (normalizationComplexPoints_chartTransition_analyticAt i j x hx).differentiableAt
  have hScalar := compactHolomorphicChartedSpace_scalarIntegrals_eq_for_partitions (μ := μ)
    3 b η s t u p w hpOne hwOne hpSupp hwSupp hpSmooth hwSmooth hSmooth hClosed hTrans hForm
  have hCurv := compactHolomorphicChartedSpace_curvaturePairings_eq_for_partitions (μ := μ)
    2 b D η u t w p hwOne hpOne hwSupp hpSupp hwSmooth hpSmooth
    (fun i => canonicalCubeReferenceCurvature_continuousOn (chartAt V i).open_target (q i) (hq i) (hqPos i))
    hSmooth hClosed hTrans (normalizationComplexPoints_canonicalCubeReferenceCurvature_pullback q hq hqPos hqFrame)
    hForm
  exact hScalar.trans (hEq.trans (congrArg ((1 / 12 : ℝ) * ·) hCurv))

end

end Uniruledness.AbelianCover
