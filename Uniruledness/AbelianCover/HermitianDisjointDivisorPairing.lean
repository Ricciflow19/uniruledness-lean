import Uniruledness.AbelianCover.AtlasDeRhamCurvaturePairing
import Uniruledness.AbelianCover.HermitianDivisorCurvatureLocalization

/-!
# Vanishing mixed pairings for disjoint holomorphic divisors
-/

namespace Uniruledness.AbelianCover

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped BigOperators ContDiff Topology

noncomputable section

variable {M E I : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M] [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] [HasContDiffBump E]

variable {c : I → OpenPartialHomeomorph M E} {A : I → I → E → E →L[ℂ] E} {g h : I → I → E → ℂ}

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The real curvature classes of line sections with disjoint zero
sets have zero mixed term against every closed degree-two class. -/
theorem atlasDeRhamTwoCurvatureSquarePairing_disjoint_lineSections
    (basis : Module.Basis (Fin 6) ℝ E) (p : I → M → ℝ) {μ : Measure E} [IsAddHaarMeasure μ]
    (hpOne : ∀ x, ∑ i, p i x = 1) (hpSupp : ∀ i, tsupport (p i) ⊆ (c i).source)
    (hpSmooth : ∀ i j, ContDiffOn ℝ 1 (fun x => p j ((c i).symm x)) (c i).target)
    (hT : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    (hA : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, HasFDerivAt ((c i).symm.trans (c j)) (A i j x) x)
    (hg : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ (g i j) x)
    (hg₀ : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, g i j x ≠ 0)
    (hh : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ (h i j) x)
    (hh₀ : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, h i j x ≠ 0)
    (m : ChartHermitianLineMetric c g) (n : ChartHermitianLineMetric c h)
    (s : ChartHolomorphicLineSection c g) (t : ChartHolomorphicLineSection c h)
    (chooseChart : M → I) (hChoose : ∀ p, p ∈ (c (chooseChart p)).source)
    (hDisjoint : ∀ p, s.coefficient (chooseChart p) ((c (chooseChart p)) p) ≠ 0 ∨
      t.coefficient (chooseChart p) ((c (chooseChart p)) p) ≠ 0)
    (D : closedChartTwoForms c A) :
    let η : AtlasDeRhamTwo c A := Submodule.Quotient.mk (chartHermitianLineMetricCurvature c A g hT hA hg hg₀ m)
    let ξ : AtlasDeRhamTwo c A := Submodule.Quotient.mk (chartHermitianLineMetricCurvature c A h hT hA hh hh₀ n)
    let Q := atlasDeRhamTwoCurvatureSquarePairing (μ := μ) basis c A p hpOne hpSupp hpSmooth
      (fun i j x hx => (hT i j x hx).contDiffAt) hA (Submodule.Quotient.mk D)
    Q (η + ξ) = Q η + Q ξ := by
  obtain ⟨m', n', hZero⟩ := chartHermitianLineMetric_disjoint_sections_localize m s n t chooseChart hChoose hDisjoint
  let η' := chartHermitianLineMetricCurvature c A g hT hA hg hg₀ m'
  let ξ' := chartHermitianLineMetricCurvature c A h hT hA hh hh₀ n'
  let Q := atlasDeRhamTwoCurvatureSquarePairing (μ := μ) basis c A p hpOne hpSupp hpSmooth
    (fun i j x hx => (hT i j x hx).contDiffAt) hA (Submodule.Quotient.mk D)
  let η : AtlasDeRhamTwo c A := Submodule.Quotient.mk (chartHermitianLineMetricCurvature c A g hT hA hg hg₀ m)
  let ξ : AtlasDeRhamTwo c A := Submodule.Quotient.mk (chartHermitianLineMetricCurvature c A h hT hA hh hh₀ n)
  have hη : η = Submodule.Quotient.mk η' := chartHermitianLineMetric_curvatureClass_eq c A g hT hA hg hg₀ m m'
  have hξ : ξ = Submodule.Quotient.mk ξ' := chartHermitianLineMetric_curvatureClass_eq c A h hT hA hh hh₀ n n'
  change Q (η + ξ) = Q η + Q ξ
  rw [hη, hξ]
  exact atlasDeRhamTwoCurvatureSquarePairing_add_of_disjoint (μ := μ) basis c A p hpOne hpSupp hpSmooth
    (fun i j x hx => (hT i j x hx).contDiffAt) hA D η' ξ' hZero

end

end Uniruledness.AbelianCover
