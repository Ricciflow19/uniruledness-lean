import Uniruledness.AbelianCover.KahlerMetricFrameChange
import Uniruledness.AbelianCover.KahlerMetricScalarIntegral
import Uniruledness.AbelianCover.KahlerScalarChartCompatibility
import Uniruledness.AbelianCover.NormalizationStokes

/-!
# The Kähler scalar integral on the normalization
-/

namespace Uniruledness.AbelianCover

open Matrix MeasureTheory MeasureTheory.Measure
open scoped BigOperators ComplexOrder ContDiff LinearAlgebra.Projectivization Manifold
  Matrix.Norms.Elementwise Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance normalizationScalar_projectiveHausdorff (I : Type) [Fintype I] :
    T2Space (ℙ ℂ (I → ℂ)) := Uniruledness.AppendixA.complexProjectivization_t2Space I

local instance normalizationScalar_charted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

local instance normalizationScalar_realAnalytic : IsManifold (𝓘(ℝ, V)) ω Z :=
  normalizationComplexPoints_isRealManifold

local instance normalizationScalar_realSmooth : IsManifold (𝓘(ℝ, V)) ∞ Z :=
  IsManifold.of_le (n := ω) le_top

/-- The normalization's scalar densities have the canonical-cube
integral formula. Its Hermitian frame changes follow from the compatible
closed forms and its analytic chart transitions. -/
theorem normalizationComplexPoints_exists_scalarIntegral_eq_canonicalCubeCurvaturePairing
    (b : Module.Basis (Fin 6) ℝ V)
    (H : Z → V → Matrix (Fin 3) (Fin 3) ℂ) (q : Z → V → ℝ)
    (η : Z → V → V [⋀^Fin 2]→L[ℝ] ℝ)
    {μ : Measure V} [IsAddHaarMeasure μ]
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
    ∃ S : Z → V → ℝ,
      (∀ i x, x ∈ (chartAt V i).target →
        (2 + 1 : ℕ) • coordinateWedgeTwo ((-1 / 2 : ℝ) • hermitianLogDeterminantCurvature (H i) x)
          (coordinateTwoFormPower (η i x) 2) = (S i x / 2) • coordinateTwoFormPower (η i x) 3) ∧
      ∃ t : Finset Z, ∃ p : t → Z → ℝ,
        (∀ i y, 0 ≤ p i y) ∧ (∀ y, ∑ i : t, p i y = 1) ∧
        (∀ i : t, tsupport (p i) ⊆ (chartAt V (i : Z)).source) ∧
        (∀ i j : t, ContDiffOn ℝ 1 (fun x => p j ((chartAt V (i : Z)).symm x))
          (chartAt V (i : Z)).target) ∧
        (∑ i : t, ∫ x in (chartAt V (i : Z)).target, p i ((chartAt V (i : Z)).symm x) *
          ((S i x / 2) * coordinateTwoFormPower (η i x) 3 b / (Nat.factorial 3 : ℝ)) ∂μ) =
          (1 / 12 : ℝ) *
            ∑ i : t, ∫ x in (chartAt V (i : Z)).target, p i ((chartAt V (i : Z)).symm x) *
              coordinateWedgeTwo (extDeriv (complexPotentialOneForm (fun y => Real.log (q i y))) x)
                (coordinateTwoFormPower (η i x) 2) b ∂μ := by
  let c (i : Z) := chartAt V i
  have hTrans := normalizationComplexPoints_chartTransition_contDiffAt
  have hChange (i j : Z) (x : Z) (hi : x ∈ (c i).source) (hj : x ∈ (c j).source) :
      ∃ P : Matrix (Fin 3) (Fin 3) ℂ, P.det ≠ 0 ∧
        H i (c i x) = Pᴴ * H j (c j x) * P ∧
        q i (c i x) = q j (c j x) * Complex.normSq ((P.det⁻¹) ^ 3) := by
    let T := (c i).symm.trans (c j)
    let P := complexChartTransitionMatrix T (c i x)
    have hSource (a d : Z) (ha : x ∈ (c a).source) (hd : x ∈ (c d).source) :
        c a x ∈ ((c a).symm.trans (c d)).source := by
      change c a x ∈ (c a).target ∧ (c a).symm (c a x) ∈ (c d).source
      exact ⟨(c a).map_source ha, ((c a).left_inv ha).symm ▸ hd⟩
    have hEval : T (c i x) = c j x := by
      change c j ((c i).symm (c i x)) = _
      rw [(c i).left_inv hi]
    have hPull := hForm i j (c i x) (hSource i j hi hj)
    change η i (c i x) = (η j (T (c i x))).compContinuousLinearMap
      ((fderiv ℂ T (c i x)).restrictScalars ℝ) at hPull
    rw [hEval] at hPull
    have hMetric := hermitianChartTransition_congruence (c i) (c j) (H i) (H j) (η i) (η j) x hi hj
      ((hTrans i j _ (hSource i j hi hj)).differentiableAt (by norm_num))
      ((hTrans j i _ (hSource j i hj hi)).differentiableAt (by norm_num))
      (hAssoc i _ ((c i).map_source hi)) (hAssoc j _ ((c j).map_source hj)) hPull
    exact ⟨P, hMetric.1, hMetric.2, hqFrame i j x hi hj⟩
  have h := compactKahlerMetric_exists_scalarIntegral_eq_canonicalCubeCurvaturePairing
    (μ := μ) 2 (by decide) b H q η hH hq hHPos hqPos hChange hSmooth hClosed hAssoc hTrans hForm
  simpa only [show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat,
    show (6 : ℝ) * 2 = 12 by norm_num] using h

/-- The normalization has a continuous scalar coefficient with the
canonical-cube integral formula, assembled from its analytic charts. -/
theorem normalizationComplexPoints_exists_globalScalarIntegral_eq_canonicalCubeCurvaturePairing
    (b : Module.Basis (Fin 6) ℝ V)
    (H : Z → V → Matrix (Fin 3) (Fin 3) ℂ) (q : Z → V → ℝ)
    (η : Z → V → V [⋀^Fin 2]→L[ℝ] ℝ)
    {μ : Measure V} [IsAddHaarMeasure μ]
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
      ∃ t : Finset Z, ∃ p : t → Z → ℝ,
        (∀ i y, 0 ≤ p i y) ∧ (∀ y, ∑ i : t, p i y = 1) ∧
        (∀ i : t, tsupport (p i) ⊆ (chartAt V (i : Z)).source) ∧
        (∀ i j : t, ContDiffOn ℝ 1 (fun x => p j ((chartAt V (i : Z)).symm x))
          (chartAt V (i : Z)).target) ∧
        (∑ i : t, ∫ x in (chartAt V (i : Z)).target, p i ((chartAt V (i : Z)).symm x) *
          ((s ((chartAt V (i : Z)).symm x) / 2) * coordinateTwoFormPower (η i x) 3 b / (Nat.factorial 3 : ℝ)) ∂μ) =
          (1 / 12 : ℝ) *
            ∑ i : t, ∫ x in (chartAt V (i : Z)).target, p i ((chartAt V (i : Z)).symm x) *
              coordinateWedgeTwo (extDeriv (complexPotentialOneForm (fun y => Real.log (q i y))) x)
                (coordinateTwoFormPower (η i x) 2) b ∂μ := by
  let c (i : Z) := chartAt V i
  obtain ⟨S, hWedge, t, p, hpNonneg, hpOne, hpSupp, hpSmooth, hEq⟩ :=
    normalizationComplexPoints_exists_scalarIntegral_eq_canonicalCubeCurvaturePairing
      b H q η (μ := μ) hH hq hHPos hqPos hqFrame hSmooth hClosed hAssoc hForm
  obtain ⟨s, hs, _⟩ := existsUnique_continuousKahlerScalar 2 (by decide) c H η S
    (fun x => ⟨x, mem_chart_source V x⟩) hH hHPos hSmooth hClosed hAssoc
    normalizationComplexPoints_chartTransition_analyticAt hForm hWedge
  have hScalar (i : Z) (x : V) (hx : x ∈ (c i).target) : s ((c i).symm x) = S i x := by
    have h := hs i ((c i).symm x) ((c i).map_target hx)
    rwa [(c i).right_inv hx] at h
  refine ⟨s, ?_, t, p, hpNonneg, hpOne, hpSupp, hpSmooth, ?_⟩
  · intro i x hx
    rw [hScalar i x hx]
    exact hWedge i x hx
  · rw [← hEq]
    apply Finset.sum_congr rfl
    intro i _
    apply setIntegral_congr_fun (c i).open_target.measurableSet
    intro x hx
    dsimp only
    rw [hScalar i x hx]

end

end Uniruledness.AbelianCover
