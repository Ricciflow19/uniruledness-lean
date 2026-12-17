import Uniruledness.AbelianCover.NormalizationHWallReferenceDensity
import Uniruledness.AbelianCover.NormalizationHWallToricDensity

/-!
# The curvature of toric divisor lines on the Fermat component of the H wall
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped ContDiff Topology

noncomputable section

private abbrev E := fermatProjectiveComplexCurve

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas)

private def logRatio (D : InvariantDivisor) (e : Fin 2) (q : E) : ℝ :=
  Real.log (R.hWallToricDensity D e q) - (hWallToricDegree D : ℝ) * Real.log (hWallReferenceDensity e q)

private theorem logRatio_eq (D : InvariantDivisor) (q : E)
    (h₀ : q ∈ hWallFermatParameterDomain 0) (h₁ : q ∈ hWallFermatParameterDomain 1) :
    R.logRatio D 1 q = R.logRatio D 0 q := by
  let t := hWallFermatParameter 0 q
  have ht : t ≠ 0 := div_ne_zero h₁ h₀
  have hN : Complex.normSq t ≠ 0 := (Complex.normSq_pos.mpr ht).ne'
  have hP : Complex.normSq (t ^ hWallToricDegree D) ≠ 0 :=
    (Complex.normSq_pos.mpr (zpow_ne_zero _ ht)).ne'
  unfold logRatio
  rw [R.hWallToricDensity_transition D q h₀ h₁, hWallReferenceDensity_transition q h₀,
    Real.log_mul (R.hWallToricDensity_pos D 0 q h₀).ne' hP,
    Real.log_mul (hWallReferenceDensity_pos 0 q h₀).ne' hN, map_zpow₀, Real.log_zpow]
  ring

private def globalLogRatio (D : InvariantDivisor) (q : E) : ℝ := by
  classical
  exact if q ∈ hWallFermatParameterDomain 0 then R.logRatio D 0 q else R.logRatio D 1 q

private theorem globalLogRatio_eq (D : InvariantDivisor) (e : Fin 2) (q : E)
    (he : q ∈ hWallFermatParameterDomain e) : R.globalLogRatio D q = R.logRatio D e q := by
  fin_cases e
  · exact ite_eq_left he
  · by_cases h₀ : q ∈ hWallFermatParameterDomain 0
    · exact (ite_eq_left h₀).trans (R.logRatio_eq D q h₀ he).symm
    · exact ite_eq_right h₀

variable (F : FermatCurveIntegrationAtlas)

private theorem globalLogRatio_eventuallyEq (D : InvariantDivisor) (i : F.indices)
    (e : Fin 2) (x : ℂ) (hx : x ∈ (F.chart i).target)
    (he : (F.chart i).symm x ∈ hWallFermatParameterDomain e) :
    (R.globalLogRatio D ∘ (F.chart i).symm) =ᶠ[𝓝 x] R.logRatio D e ∘ (F.chart i).symm := by
  filter_upwards [(hWallFermatParameter_analyticAt (F.analysisChart i) x hx e he).1] with y hy
  exact R.globalLogRatio_eq D e ((F.chart i).symm y) hy

set_option backward.isDefEq.respectTransparency false in
private theorem globalLogRatio_smooth (D : InvariantDivisor) (i : F.indices) :
    ContDiffOn ℝ ∞ (R.globalLogRatio D ∘ (F.chart i).symm) (F.chart i).target := by
  intro x hx
  have h := hWallFermatParameterDomain_cover ((F.chart i).symm x)
  obtain ⟨e, he⟩ : ∃ e, (F.chart i).symm x ∈ hWallFermatParameterDomain e :=
    h.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)
  have hm := (R.hWallToricDensity_contDiffAt D (F.analysisChart i) e x hx he).log
    (R.hWallToricDensity_pos D e ((F.chart i).symm x) he).ne'
  have hn := (F.referenceDensity_contDiffAt i e x hx).log
    (hWallReferenceDensity_pos e ((F.chart i).symm x) he).ne'
  exact ((hm.sub (contDiffAt_const.mul hn)).congr_of_eventuallyEq
    (R.globalLogRatio_eventuallyEq F D i e x hx he)).contDiffWithinAt

set_option maxHeartbeats 3800000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the Fermat component a toric divisor restricts to three times
its H-wall degree times the projective curvature class. -/
theorem hWallPullback_adaptedToricDivisorCurvatureClass (D : InvariantDivisor) :
    F.hWallPullback R.analyticChart R.cover (R.adaptedToricDivisorCurvatureClass D) =
      (3 * (hWallToricDegree D : ℝ)) • F.projectiveCurvatureClass := by
  rw [R.hWallPullback_adaptedToricDivisorCurvatureClass_mk F D]
  let A := holomorphicAtlasDerivative F.chart
  let β := R.hWallToricPullbackForm F D
  let ξ := (3 * (hWallToricDegree D : ℝ)) • F.projectiveCurvature
  change (Submodule.Quotient.mk β : AtlasDeRhamTwo F.chart A) = Submodule.Quotient.mk ξ
  apply atlasDeRhamTwo_eq_of_globalComplexPotential F.chart A F.transition_analyticAt
    (fun i j x hx => (F.transition_analyticAt i j x hx).differentiableAt.hasFDerivAt)
    (R.globalLogRatio D) (R.globalLogRatio_smooth F D) β ξ
  intro i x hx
  have h := hWallFermatParameterDomain_cover ((F.chart i).symm x)
  obtain ⟨e, he⟩ : ∃ e, (F.chart i).symm x ∈ hWallFermatParameterDomain e :=
    h.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)
  let m := R.hWallToricDensity D e ∘ (F.chart i).symm
  let n := hWallReferenceDensity e ∘ (F.chart i).symm
  let degree : ℝ := hWallToricDegree D
  have hm : ContDiffAt ℝ 2 (fun y => Real.log (m y)) x :=
    ((R.hWallToricDensity_contDiffAt D (F.analysisChart i) e x hx he).log
      (R.hWallToricDensity_pos D e ((F.chart i).symm x) he).ne').of_le (by simp)
  have hn : ContDiffAt ℝ 2 (fun y => Real.log (n y)) x :=
    ((F.referenceDensity_contDiffAt i e x hx).log
      (hWallReferenceDensity_pos e ((F.chart i).symm x) he).ne').of_le (by simp)
  have hLoc : R.globalLogRatio D ∘ (F.chart i).symm =ᶠ[𝓝 x]
      fun y => Real.log (m y) + (-degree) * Real.log (n y) := by
    refine (R.globalLogRatio_eventuallyEq F D i e x hx he).mono ?_
    intro y hy
    rw [hy]
    change Real.log (m y) - degree * Real.log (n y) =
      Real.log (m y) + (-degree) * Real.log (n y)
    ring
  have hScale : ContDiffAt ℝ 2 (fun y => (-degree) * Real.log (n y)) x :=
    contDiffAt_const.mul hn
  rw [conjugatePotentialCurvature_congr hLoc, extDeriv_complexPotentialOneForm_add hm hScale,
    extDeriv_complexPotentialOneForm_const_mul (-degree) hn]
  change β.val i x - (3 * degree) • F.projectiveCurvature.val i x =
    hermitianLineCurvature m x + (-degree) • hermitianLineCurvature n x
  rw [R.pullback_toricCurvature_apply F D i e x hx he, F.referenceDensity_curvature i e x hx he,
    smul_smul, show -degree * (3 : ℝ) = -(3 * degree) by ring, sub_eq_add_neg]
  let γ := F.projectiveCurvature.val i x
  have hNeg : (-(3 * degree) : ℝ) • γ = -((3 * degree) • γ) := by
    ext v
    change -(3 * degree) * γ v = -(3 * degree * γ v)
    ring
  exact congrArg (fun v => hermitianLineCurvature m x + v) hNeg.symm

end NormalizationExceptionalDivisorAtlas

end

end Uniruledness.AbelianCover
