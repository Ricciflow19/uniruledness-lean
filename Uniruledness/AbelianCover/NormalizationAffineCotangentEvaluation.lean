import Uniruledness.AbelianCover.AnalyticEvaluationCotangent
import Uniruledness.AbelianCover.NormalizationAffineOpenSections
import Uniruledness.AbelianCover.SchemeCotangentPresheaf

/-!
# Analytic evaluation of the normalization's affine cotangent sections
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

local instance affineCotangentEvalIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance affineCotangentEvalCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ) ≫ toricStructureMap ℂ
private abbrev K := Spec (CommRingCat.of ℂ)
private abbrev M := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at an ordinary normalization point preserves the
complex constants of every affine open containing that point. -/
theorem normalizationAffineOpenEvaluation_ground {U : Z.Opens}
    (hU : IsAffineOpen U) (q : M) (hq : normalizationComplexPointSupport q ∈ U) :
    schemeSectionsGroundHom ℂ p U ≫ CommRingCat.ofHom (normalizationAffineOpenEvaluation hU q hq) =
      𝟙 (CommRingCat.of ℂ) := by
  let k := IsAffineOpen.SpecMap_appLE_fromSpec p (isAffineOpen_top K) hU (by simp)
  have hUground : Spec.map (schemeSectionsGroundHom ℂ p U) = hU.fromSpec ≫ p := by
    have h := k
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
    exact h
  apply Spec.map_injective
  rw [Spec.map_comp, hUground, ← Category.assoc, normalizationAffineOpenEvaluation_spec, Spec.map_id]
  exact (normalizationComplexPointEquiv.symm q).property

/-- Evaluation of affine regular functions as a complex algebra homomorphism. -/
def normalizationAffineOpenAlgEvaluation {U : Z.Opens}
    (hU : IsAffineOpen U) (q : M) (hq : normalizationComplexPointSupport q ∈ U) :
    letI := (schemeSectionsGroundHom ℂ p U).hom.toAlgebra
    Γ(Z, U) →ₐ[ℂ] ℂ := by
  letI := (schemeSectionsGroundHom ℂ p U).hom.toAlgebra
  refine ⟨normalizationAffineOpenEvaluation hU q hq, ?_⟩
  intro a
  exact ConcreteCategory.congr_hom (normalizationAffineOpenEvaluation_ground hU q hq) a

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A regular section on an affine open determines a holomorphic
family of evaluations at each coordinate point lying over that open. -/
theorem normalizationAffineOpen_has_analyticAlgebraEvaluation {U : Z.Opens}
    (hU : IsAffineOpen U) (A : NormalizationComplexAnalyticChart)
    (x : V) (hx : x ∈ A.chart.target)
    (hUq : normalizationComplexPointSupport (A.chart.symm x) ∈ U) :
    letI := (schemeSectionsGroundHom ℂ p U).hom.toAlgebra
    ∃ e : V → (Γ(Z, U) →ₐ[ℂ] ℂ),
      (∀ r, AnalyticAt ℂ (fun y => e y r) x) ∧
      (∀ y (hy : normalizationComplexPointSupport (A.chart.symm y) ∈ U),
        e y = normalizationAffineOpenAlgEvaluation hU (A.chart.symm y) hy) := by
  classical
  letI := (schemeSectionsGroundHom ℂ p U).hom.toAlgebra
  let E (y : V) : Γ(Z, U) →ₐ[ℂ] ℂ :=
    if hy : normalizationComplexPointSupport (A.chart.symm y) ∈ U then
      normalizationAffineOpenAlgEvaluation hU (A.chart.symm y) hy
    else normalizationAffineOpenAlgEvaluation hU (A.chart.symm x) hUq
  refine ⟨E, ?_, fun y hy => by simp only [E, dite_eq_left hy]⟩
  intro r
  apply (normalizationAffineSectionValue_analyticAt hU r A x hx hUq).congr
  have hNear := (A.chart.symm.continuousAt hx).eventually
    ((normalizationComplexPointSupport_isOpen_preimage U).eventually_mem hUq)
  filter_upwards [hNear] with y hy
  change normalizationComplexPointSupport (A.chart.symm y) ∈ U at hy
  change _ = E y r
  unfold E
  rw [normalizationAffineSectionValue, dite_eq_left hy, dite_eq_left hy]
  rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The affine logarithmic differential of a regular unit evaluates to
the holomorphic logarithmic derivative of that section in the chart. -/
theorem normalizationAffineOpen_logarithmicCotangentEvaluation {U : Z.Opens}
    (hU : IsAffineOpen U) (A : NormalizationComplexAnalyticChart)
    (x : V) (hx : x ∈ A.chart.target)
    (hUq : normalizationComplexPointSupport (A.chart.symm x) ∈ U) (u : Γ(Z, U)ˣ) :
    letI := (schemeSectionsGroundHom ℂ p U).hom.toAlgebra
    ∃ (e : V → (Γ(Z, U) →ₐ[ℂ] ℂ)) (hE : ∀ r, AnalyticAt ℂ (fun y => e y r) x),
      analyticEvaluationCotangent e x hE ((↑u⁻¹ : Γ(Z, U)) •
        KaehlerDifferential.D ℂ Γ(Z, U) (u : Γ(Z, U))) =
        (normalizationAffineSectionValue hU (u : Γ(Z, U)) (A.chart.symm x))⁻¹ •
          fderiv ℂ (fun y => normalizationAffineSectionValue hU (u : Γ(Z, U)) (A.chart.symm y)) x := by
  classical
  letI := (schemeSectionsGroundHom ℂ p U).hom.toAlgebra
  obtain ⟨e, hE, hRestrict⟩ := normalizationAffineOpen_has_analyticAlgebraEvaluation hU A x hx hUq
  refine ⟨e, hE, ?_⟩
  let F (y : V) := normalizationAffineSectionValue hU (u : Γ(Z, U)) (A.chart.symm y)
  have hNear := (A.chart.symm.continuousAt hx).eventually
    ((normalizationComplexPointSupport_isOpen_preimage U).eventually_mem hUq)
  have hGerm : (fun y => e y (u : Γ(Z, U))) =ᶠ[𝓝 x] F := by
    filter_upwards [hNear] with y hy
    change normalizationComplexPointSupport (A.chart.symm y) ∈ U at hy
    rw [hRestrict y hy]
    unfold F normalizationAffineSectionValue
    rw [dite_eq_left hy]
    rfl
  change _ = (F x)⁻¹ • fderiv ℂ F x
  rw [analyticEvaluationCotangent_unit_dlog, hGerm.eq_of_nhds, hGerm.fderiv_eq]

end

end Uniruledness.AbelianCover
