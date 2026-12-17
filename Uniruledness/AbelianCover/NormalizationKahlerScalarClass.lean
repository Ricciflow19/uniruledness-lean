import Uniruledness.AbelianCover.NormalizationCanonicalCubeReferenceMetric
import Uniruledness.AbelianCover.NormalizationCurvaturePairingExactChange

/-!
# The Kähler scalar integral on the normalization depends only on its class
-/

namespace Uniruledness.AbelianCover

open Matrix MeasureTheory MeasureTheory.Measure
open scoped BigOperators ComplexOrder ContDiff LinearAlgebra.Projectivization Matrix.Norms.Elementwise Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance normalizationScalarClass_projectiveHausdorff (I : Type) [Fintype I] :
    T2Space (ℙ ℂ (I → ℂ)) := Uniruledness.AppendixA.complexProjectivization_t2Space I

local instance normalizationScalarClass_charted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

set_option maxRecDepth 3072 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two Kähler forms on the normalization whose difference is globally
exact have equal total scalar integrals in any finite smooth partition. -/
theorem normalizationComplexPoints_kahlerScalarIntegrals_eq_of_exact_difference
    (b : Module.Basis (Fin 6) ℝ V)
    (H : Fin 2 → Z → V → Matrix (Fin 3) (Fin 3) ℂ)
    (η : Fin 2 → Z → V → V [⋀^Fin 2]→L[ℝ] ℝ) (θ : Z → V → V →L[ℝ] ℝ)
    {μ : Measure V} [IsAddHaarMeasure μ] (t : Finset Z) (p : t → Z → ℝ)
    (hpOne : ∀ x, ∑ i : t, p i x = 1)
    (hpSupp : ∀ i : t, tsupport (p i) ⊆ (chartAt V (i : Z)).source)
    (hpSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => p j ((chartAt V (i : Z)).symm x))
      (chartAt V (i : Z)).target)
    (hH : ∀ e i, ContDiffOn ℝ 2 (H e i) (chartAt V i).target)
    (hHPos : ∀ e i, ∀ y ∈ (chartAt V i).target, (H e i y).PosDef)
    (hSmooth : ∀ e i, ContDiffOn ℝ ∞ (η e i) (chartAt V i).target)
    (hClosed : ∀ e i, ∀ x ∈ (chartAt V i).target, extDeriv (η e i) x = 0)
    (hAssoc : ∀ e i, ∀ x ∈ (chartAt V i).target, ∀ j l : Fin 3, ∀ a d : ℂ,
      η e i x ![Pi.single j a, Pi.single l d] = (star a * H e i x j l * d).im)
    (hForm : ∀ e i j, ∀ x ∈ ((chartAt V i).symm.trans (chartAt V j)).source,
      η e i x = (η e j (((chartAt V i).symm.trans (chartAt V j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((chartAt V i).symm.trans (chartAt V j)) x).restrictScalars ℝ))
    (hθ : ∀ i, ContDiffOn ℝ 1 (θ i) (chartAt V i).target)
    (hθForm : ∀ i j : Z, ∀ x ∈ ((chartAt V i).symm.trans (chartAt V j)).source,
      θ i x = (θ j (((chartAt V i).symm.trans (chartAt V j)) x)).comp
        ((fderiv ℂ ((chartAt V i).symm.trans (chartAt V j)) x).restrictScalars ℝ))
    (hExact : ∀ i, ∀ x ∈ (chartAt V i).target,
      η 0 i x - η 1 i x = extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ 0 (θ i y)) x) :
    ∃ s : Fin 2 → C(Z, ℝ),
      (∀ e i x, x ∈ (chartAt V i).target →
        (2 + 1 : ℕ) • coordinateWedgeTwo ((-1 / 2 : ℝ) • hermitianLogDeterminantCurvature (H e i) x)
          (coordinateTwoFormPower (η e i x) 2) =
        (s e ((chartAt V (i : Z)).symm x) / 2) • coordinateTwoFormPower (η e i x) 3) ∧
      (∑ i : t, ∫ x in (chartAt V (i : Z)).target, p i ((chartAt V (i : Z)).symm x) *
        ((s 0 ((chartAt V (i : Z)).symm x) / 2) * coordinateTwoFormPower (η 0 i x) 3 b /
          (Nat.factorial 3 : ℝ)) ∂μ) =
      ∑ i : t, ∫ x in (chartAt V (i : Z)).target, p i ((chartAt V (i : Z)).symm x) *
        ((s 1 ((chartAt V (i : Z)).symm x) / 2) * coordinateTwoFormPower (η 1 i x) 3 b /
          (Nat.factorial 3 : ℝ)) ∂μ := by
  obtain ⟨q, hq, hqPos, hqFrame⟩ := normalizationComplexPoints_exists_smoothCanonicalCubeReferenceDensity
  have hScalar (e : Fin 2) :=
    normalizationComplexPoints_exists_globalScalarIntegral_eq_canonicalCubeCurvaturePairing_for_partition
      b (H e) q (η e) (μ := μ) t p hpOne hpSupp hpSmooth (hH e) (fun i => (hq i).of_le (by simp))
      (hHPos e) hqPos hqFrame (hSmooth e) (hClosed e) (hAssoc e) (hForm e)
  choose s hs hIntegral using hScalar
  refine ⟨s, hs, ?_⟩
  rw [hIntegral 0, hIntegral 1]
  apply congrArg ((1 / 12 : ℝ) * ·)
  refine normalizationComplexPoints_canonicalCubeCurvaturePairing_eq_of_exact_difference
    b q (η 0) (η 1) θ (μ := μ) t p hpOne hpSupp hpSmooth hq hqPos hqFrame ?_ ?_ ?_ hθ hθForm hExact
  · intro σ hσ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl
    · exact hSmooth 0
    · exact hSmooth 1
  · intro σ hσ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl
    · exact hClosed 0
    · exact hClosed 1
  · intro σ hσ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl
    · exact hForm 0
    · exact hForm 1

end

end Uniruledness.AbelianCover
