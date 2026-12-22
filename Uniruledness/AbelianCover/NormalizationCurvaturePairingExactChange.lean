import Uniruledness.AbelianCover.CurvaturePairingExactChange
import Uniruledness.AbelianCover.NormalizationKahlerIntegralPartition

/-!
# The canonical cube pairing on the normalization depends on the Kähler class
-/

namespace Uniruledness.AbelianCover

open MeasureTheory MeasureTheory.Measure ContinuousAlternatingMap
open scoped BigOperators ContDiff LinearAlgebra.Projectivization Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance normalizationExact_projectiveHausdorff (I : Type) [Fintype I] :
    T2Space (ℙ ℂ (I → ℂ)) := Uniruledness.AppendixA.complexProjectivization_t2Space I

local instance normalizationExact_charted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the normalization, adding a globally exact two-form to a closed
Kähler representative preserves its canonical cube curvature pairing
in every finite smooth chart partition. -/
theorem normalizationComplexPoints_canonicalCubeCurvaturePairing_eq_of_exact_difference
    (b : Module.Basis (Fin 6) ℝ V) (q : Z → V → ℝ)
    (η ξ : Z → V → V [⋀^Fin 2]→L[ℝ] ℝ) (θ : Z → V → V →L[ℝ] ℝ)
    {μ : Measure V} [IsAddHaarMeasure μ] (t : Finset Z) (p : t → Z → ℝ)
    (hpOne : ∀ x, ∑ i : t, p i x = 1)
    (hpSupp : ∀ i : t, tsupport (p i) ⊆ (chartAt V (i : Z)).source)
    (hpSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => p j ((chartAt V (i : Z)).symm x))
      (chartAt V (i : Z)).target)
    (hq : ∀ i : Z, ContDiffOn ℝ ∞ (q i) (chartAt V i).target)
    (hqPos : ∀ i : Z, ∀ y ∈ (chartAt V i).target, 0 < q i y)
    (hqFrame : ∀ i j : Z, ∀ x ∈ (chartAt V i).source, x ∈ (chartAt V j).source →
      q i (chartAt V i x) = q j (chartAt V j x) *
        Complex.normSq (((complexChartTransitionMatrix
          ((chartAt V i).symm.trans (chartAt V j)) (chartAt V i x)).det⁻¹) ^ 3))
    (hSmooth : ∀ σ ∈ ({η, ξ} : Set (Z → V → V [⋀^Fin 2]→L[ℝ] ℝ)),
      ∀ i, ContDiffOn ℝ ∞ (σ i) (chartAt V i).target)
    (hClosed : ∀ σ ∈ ({η, ξ} : Set (Z → V → V [⋀^Fin 2]→L[ℝ] ℝ)),
      ∀ i, ∀ x ∈ (chartAt V i).target, extDeriv (σ i) x = 0)
    (hForm : ∀ σ ∈ ({η, ξ} : Set (Z → V → V [⋀^Fin 2]→L[ℝ] ℝ)),
      ∀ i j : Z, ∀ x ∈ ((chartAt V i).symm.trans (chartAt V j)).source,
        σ i x = (σ j (((chartAt V i).symm.trans (chartAt V j)) x)).compContinuousLinearMap
          ((fderiv ℂ ((chartAt V i).symm.trans (chartAt V j)) x).restrictScalars ℝ))
    (hθ : ∀ i, ContDiffOn ℝ 1 (θ i) (chartAt V i).target)
    (hθForm : ∀ i j : Z, ∀ x ∈ ((chartAt V i).symm.trans (chartAt V j)).source,
      θ i x = (θ j (((chartAt V i).symm.trans (chartAt V j)) x)).comp
        ((fderiv ℂ ((chartAt V i).symm.trans (chartAt V j)) x).restrictScalars ℝ))
    (hExact : ∀ i, ∀ x ∈ (chartAt V i).target,
      η i x - ξ i x = extDeriv (fun y => ofSubsingleton ℝ V ℝ 0 (θ i y)) x) :
    (∑ i : t, ∫ x in (chartAt V (i : Z)).target, p i ((chartAt V (i : Z)).symm x) *
      coordinateWedgeTwo (extDeriv (complexPotentialOneForm (fun y => Real.log (q i y))) x)
        (coordinateTwoFormPower (η i x) 2) b ∂μ) =
    ∑ i : t, ∫ x in (chartAt V (i : Z)).target, p i ((chartAt V (i : Z)).symm x) *
      coordinateWedgeTwo (extDeriv (complexPotentialOneForm (fun y => Real.log (q i y))) x)
        (coordinateTwoFormPower (ξ i x) 2) b ∂μ := by
  let c (i : t) := chartAt V (i : Z)
  let A (i j : t) (x : V) := fderiv ℂ ((c i).symm.trans (c j)) x
  let D (i : t) := extDeriv (complexPotentialOneForm (fun y => Real.log (q i y)))
  have hTrans (i j : t) (x : V) (hx : x ∈ ((c i).symm.trans (c j)).source) :=
    normalizationComplexPoints_chartTransition_analyticAt (i : Z) (j : Z) x hx
  refine finiteHolomorphicAtlas_curvatureIntegral_eq_of_exact_difference (μ := μ)
    b c A p D (fun i => η i) (fun i => ξ i) (fun i => θ i) hpOne hpSupp hpSmooth
    (fun i j x hx => (hTrans i j x hx).contDiffAt)
    (fun i j x hx => (hTrans i j x hx).differentiableAt.hasFDerivAt) ?_ ?_ ?_
    (fun i => hθ i) (fun i j x hx => hθForm i j x hx) (fun i x hx => hExact i x hx)
  · intro σ hσ i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl | rfl
    · exact canonicalCubeReferenceCurvature_contDiffOn (c i).open_target (q i) (hq i) (hqPos i)
    · exact hSmooth η (by simp) i
    · exact hSmooth ξ (by simp) i
  · intro σ hσ i x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl | rfl
    · exact canonicalCubeReferenceCurvature_closed
        ((hq i).contDiffAt ((c i).open_target.mem_nhds hx) |>.of_le (by simp)) (hqPos i x hx)
    · exact hClosed η (by simp) i x hx
    · exact hClosed ξ (by simp) i x hx
  · intro σ hσ i j x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl | rfl
    · exact normalizationComplexPoints_canonicalCubeReferenceCurvature_pullback q
        (fun i => (hq i).of_le (by simp)) hqPos hqFrame i j x hx
    · exact hForm η (by simp) i j x hx
    · exact hForm ξ (by simp) i j x hx

end

end Uniruledness.AbelianCover
