import Uniruledness.AbelianCover.KahlerDeterminantScalarWedge
import Uniruledness.AbelianCover.HermitianCurvaturePairing

/-!
# Integrating the Kähler scalar wedge formula on a finite atlas
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory MeasureTheory.Measure ContinuousAlternatingMap
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev Form (n : ℕ) := E [⋀^Fin n]→L[ℝ] ℝ

/-- The pointwise wedge identity gives the normalized scalar-curvature density
in terms of determinant curvature. The scalar input is the real Ricci trace. -/
theorem kahlerScalarCurvature_density_eq_curvaturePairing (k : ℕ)
    (η D : Form (E := E) 2) (S : ℝ) (v : Fin (2 * k + 2) → E)
    (hWedge : (k + 1) • coordinateWedgeTwo ((-1 / 2 : ℝ) • D) (coordinateTwoFormPower η k) =
      (S / 2) • coordinateTwoFormPower η (k + 1)) :
    (S / 2) * coordinateTwoFormPower η (k + 1) v / ((k + 1).factorial : ℝ) =
      (-1 / (2 * (k.factorial : ℝ))) * coordinateWedgeTwo D (coordinateTwoFormPower η k) v := by
  let L := coordinateWedgeTwoLinearLeft (coordinateTwoFormPower η k)
  let eval := ContinuousAlternatingMap.apply ℝ E ℝ v
  change (k + 1) • L ((-1 / 2 : ℝ) • D) = _ at hWedge
  have h := congrArg eval hWedge
  simp only [map_nsmul, map_smul, nsmul_eq_mul, smul_eq_mul] at h
  change ((k + 1 : ℕ) : ℝ) * (-1 / 2 * coordinateWedgeTwo D (coordinateTwoFormPower η k) v) =
    S / 2 * coordinateTwoFormPower η (k + 1) v at h
  rw [← h, Nat.factorial_succ, Nat.cast_mul]
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hk, hf]

variable {M I ι : Type*} [TopologicalSpace M] [MeasurableSpace E] [BorelSpace E]
  [Fintype I] [DecidableEq I] [Fintype ι]

/-- Integrating the normalized pointwise identity with chart weights gives
the scalar curvature integral as the determinant curvature pairing. -/
theorem finiteAtlasKahlerScalarIntegral_eq_determinantCurvaturePairing
    (k : ℕ) (v : Fin (2 * k + 2) → E) (c : ι → OpenPartialHomeomorph M E)
    (p : ι → M → ℝ) (H : ι → E → Matrix I I ℂ) (η : ι → E → Form (E := E) 2)
    (S : ι → E → ℝ) (μ : Measure E) [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (hWedge : ∀ i x, x ∈ (c i).target →
      (k + 1) • coordinateWedgeTwo ((-1 / 2 : ℝ) • hermitianLogDeterminantCurvature (H i) x)
        (coordinateTwoFormPower (η i x) k) =
        (S i x / 2) • coordinateTwoFormPower (η i x) (k + 1)) :
    (∑ i, ∫ x in (c i).target, p i ((c i).symm x) *
      ((S i x / 2) * coordinateTwoFormPower (η i x) (k + 1) v / ((k + 1).factorial : ℝ)) ∂μ) =
      (-1 / (2 * (k.factorial : ℝ))) *
        ∑ i, ∫ x in (c i).target, p i ((c i).symm x) *
          coordinateWedgeTwo (hermitianLogDeterminantCurvature (H i) x)
            (coordinateTwoFormPower (η i x) k) v ∂μ := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (c i).open_target.measurableSet
  intro x hx
  dsimp only
  rw [kahlerScalarCurvature_density_eq_curvaturePairing k _ _ _ v (hWedge i x hx)]
  ring

/-- If the difference paired with the wedge power integrates to zero,
the separate curvature pairings agree whenever both are integrable. -/
theorem finiteAtlasCurvaturePairing_eq_of_difference_integral_eq_zero
    (k : ℕ) (v : Fin (2 * k + 2) → E) (c : ι → OpenPartialHomeomorph M E)
    (p : ι → M → ℝ) (D G η : ι → E → Form (E := E) 2) (μ : Measure E)
    (hD : ∀ i, IntegrableOn (fun x => p i ((c i).symm x) *
      coordinateWedgeTwo (D i x) (coordinateTwoFormPower (η i x) k) v) (c i).target μ)
    (hG : ∀ i, IntegrableOn (fun x => p i ((c i).symm x) *
      coordinateWedgeTwo (G i x) (coordinateTwoFormPower (η i x) k) v) (c i).target μ)
    (hZero : (∑ i, ∫ x in (c i).target, p i ((c i).symm x) *
      coordinateWedgeTwo (D i x - G i x) (coordinateTwoFormPower (η i x) k) v ∂μ) = 0) :
    (∑ i, ∫ x in (c i).target, p i ((c i).symm x) *
      coordinateWedgeTwo (D i x) (coordinateTwoFormPower (η i x) k) v ∂μ) =
    ∑ i, ∫ x in (c i).target, p i ((c i).symm x) *
      coordinateWedgeTwo (G i x) (coordinateTwoFormPower (η i x) k) v ∂μ := by
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib, ← hZero]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_sub (hD i) (hG i)]
  apply setIntegral_congr_fun (c i).open_target.measurableSet
  intro x hx
  let L := coordinateWedgeTwoLinearLeft (coordinateTwoFormPower (η i x) k)
  change p i ((c i).symm x) * L (D i x) v - p i ((c i).symm x) * L (G i x) v =
    p i ((c i).symm x) * L (D i x - G i x) v
  rw [map_sub, ContinuousAlternatingMap.sub_apply, mul_sub]

variable [T2Space M] [CompactSpace M] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [HasContDiffBump E]
  {μ : Measure E} [IsAddHaarMeasure μ]

/-- The chart integral of the normalized scalar wedge equals the pairing with
any other positive determinant metric having the same transition factors. -/
theorem compactHolomorphicChartedSpace_scalarIntegral_eq_referenceCurvaturePairing
    (k : ℕ) (b : Module.Basis (Fin (2 * k + 2)) ℝ E)
    (H G : M → E → Matrix I I ℂ) (η : M → E → Form (E := E) 2) (S : M → E → ℝ)
    (hH : ∀ i : M, ContDiffOn ℝ 2 (fun y => (H i y).det.re) (chartAt E i).target)
    (hG : ∀ i : M, ContDiffOn ℝ 2 (fun y => (G i y).det.re) (chartAt E i).target)
    (hHPos : ∀ i : M, ∀ y ∈ (chartAt E i).target, 0 < (H i y).det.re)
    (hGPos : ∀ i : M, ∀ y ∈ (chartAt E i).target, 0 < (G i y).det.re)
    (hChange : ∀ i j : M, ∀ x ∈ (chartAt E i).source, x ∈ (chartAt E j).source →
      ∃ P : Matrix I I ℂ, P.det ≠ 0 ∧
        H i (chartAt E i x) = Pᴴ * H j (chartAt E j x) * P ∧
        G i (chartAt E i x) = Pᴴ * G j (chartAt E j x) * P)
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
        (-1 / (2 * (k.factorial : ℝ))) *
          ∑ i : t, ∫ x in (chartAt E (i : M)).target, p i ((chartAt E (i : M)).symm x) *
            coordinateWedgeTwo (hermitianLogDeterminantCurvature (G i) x)
              (coordinateTwoFormPower (η i x) k) b ∂μ := by
  have hLocal (i : M) := exists_smooth_localPrimitive_of_closedTwoForm (chartAt E i).open_target
    (η i) (hSmooth i) (hClosed i)
  obtain ⟨t, p, hpNonneg, hpOne, hpSupp, hpSmooth, hZero⟩ :=
    integral_hermitianLogDeterminantCurvature_difference_wedge_power_eq_zero_smoothPartition
      (μ := μ) k b H G η hH hG hHPos hGPos hChange hLocal hTrans hForm
  refine ⟨t, p, hpNonneg, hpOne, hpSupp, hpSmooth, ?_⟩
  let c (i : t) := chartAt E (i : M)
  have hβ (i : t) : ContinuousOn (fun x => coordinateTwoFormPower (η i x) k) (c i).target :=
    (coordinateTwoFormPower_smooth_closed (c i).open_target (η i) (hLocal i) k).1.continuousOn
  have hEqual := finiteAtlasCurvaturePairing_eq_of_difference_integral_eq_zero k b c p
    (fun i => hermitianLogDeterminantCurvature (H i)) (fun i => hermitianLogDeterminantCurvature (G i))
    (fun i => η i) μ
    (fun i => integrableOn_weightedHermitianCurvaturePairing (c i) (p i) (H i) _ b
      (hpSupp i) (hpSmooth i i).continuousOn (hH i) (hHPos i) (hβ i))
    (fun i => integrableOn_weightedHermitianCurvaturePairing (c i) (p i) (G i) _ b
      (hpSupp i) (hpSmooth i i).continuousOn (hG i) (hGPos i) (hβ i)) hZero
  exact (finiteAtlasKahlerScalarIntegral_eq_determinantCurvaturePairing k b c p
    (fun i => H i) (fun i => η i) (fun i => S i) μ (fun i => hWedge i)).trans
    (congrArg ((-1 / (2 * (k.factorial : ℝ))) * ·) hEqual)

end

end Uniruledness.AbelianCover
