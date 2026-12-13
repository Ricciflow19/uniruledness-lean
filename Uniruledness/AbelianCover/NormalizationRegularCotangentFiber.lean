import Uniruledness.AbelianCover.NormalizationAnalyticCotangentRegularDifferential
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Regular cotangent evaluations and localization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite TopologicalSpace
  Uniruledness.AppendixA

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev X := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev T := V →L[ℂ] ℂ
private abbrev c (i : Z) := (normalizationComplexPoint_has_analyticChart i).choose.chart
private abbrev ground := toricKummerCoverMap ℂ (hBranchRatio ℂ) ≫ toricStructureMap ℂ
private abbrev groundAlgebra (U : X.Opens) : Algebra ℂ Γ(X, U) :=
  (schemeSectionsGroundHom ℂ ground U).hom.toAlgebra

variable {U W : X.Opens}

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise evaluation of regular cotangent sections in an ordinary
complex chart, as a complex-linear map. -/
def normalizationRegularCotangentEvaluation (hU : IsAffineOpen U) (i : Z)
    (x : cotangentChartDomain c (normalizationComplexOpen U) i) :
    letI := groundAlgebra U
    Ω[Γ(X, U)⁄ℂ] →ₗ[ℂ] T := by
  letI := groundAlgebra U
  let ev : holomorphicCotangentSections c (normalizationComplexOpen U) →ₗ[ℂ] T :=
    { toFun := fun α => α.val i x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact ev.comp (normalizationAffineCotangentSection hU)

set_option backward.isDefEq.respectTransparency false in
theorem normalizationRegularCotangentEvaluation_D (hU : IsAffineOpen U) (i : Z)
    (x : cotangentChartDomain c (normalizationComplexOpen U) i) (r : Γ(X, U)) :
    letI := groundAlgebra U
    normalizationRegularCotangentEvaluation hU i x (KaehlerDifferential.D ℂ Γ(X, U) r) =
      fderiv ℂ (normalizationAffineSectionValue hU r ∘ (c i).symm) x.val := by
  letI := groundAlgebra U
  change (normalizationAffineCotangentSection hU (KaehlerDifferential.D ℂ Γ(X, U) r)).val i x = _
  rw [normalizationAffineCotangentSection_D]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem normalizationRegularCotangentEvaluation_smul (hU : IsAffineOpen U) (i : Z)
    (x : cotangentChartDomain c (normalizationComplexOpen U) i) (r : Γ(X, U)) :
    letI := groundAlgebra U
    ∀ α : Ω[Γ(X, U)⁄ℂ], normalizationRegularCotangentEvaluation hU i x (r • α) =
      normalizationAffineOpenEvaluation hU ((c i).symm x.val) x.property.2 r •
        normalizationRegularCotangentEvaluation hU i x α := by
  letI := groundAlgebra U
  letI : Module Γ(X, U) T :=
    Module.compHom _ (normalizationAffineOpenEvaluation hU ((c i).symm x.val) x.property.2)
  intro α
  exact (normalizationAffineCotangentFiberMap hU i x.val x.property).map_smul r α

private def restrictionAlgHom (h : W ≤ U) :
    letI := groundAlgebra U
    letI := groundAlgebra W
    Γ(X, U) →ₐ[ℂ] Γ(X, W) := by
  letI := groundAlgebra U
  letI := groundAlgebra W
  exact ⟨(X.presheaf.map (homOfLE h).op).hom, fun a =>
    ConcreteCategory.congr_hom (schemeSectionsGroundHom_naturality ℂ ground (homOfLE h).op) a⟩

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
/-- At a point of a principal open, passing to the localized ring
adds no new directions to the image of the regular cotangent module. -/
theorem normalizationRegularCotangentEvaluation_range_basicOpen
    (hU : IsAffineOpen U) (i : Z) (r : Γ(X, U))
    (x : cotangentChartDomain c (normalizationComplexOpen (X.basicOpen r)) i) :
    letI := groundAlgebra U
    letI := groundAlgebra (X.basicOpen r)
    (normalizationRegularCotangentEvaluation (hU.basicOpen r) i x).range ≤
      (normalizationRegularCotangentEvaluation hU i
        ⟨x.val, cotangentChartDomain_mono c (normalizationComplexOpen_mono (X.basicOpen_le r)) i x.property⟩).range := by
  let W := X.basicOpen r
  let h := X.basicOpen_le r
  let hW := hU.basicOpen r
  letI := groundAlgebra U
  letI := groundAlgebra W
  let β := restrictionAlgHom h
  letI : Algebra Γ(X, U) Γ(X, W) := β.toRingHom.toAlgebra
  letI : IsScalarTower ℂ Γ(X, U) Γ(X, W) := IsScalarTower.of_algebraMap_eq fun a => (β.commutes a).symm
  haveI : IsLocalization.Away r Γ(X, W) := hU.isLocalization_basicOpen r
  let x' : cotangentChartDomain c (normalizationComplexOpen U) i :=
    ⟨x.val, cotangentChartDomain_mono c (normalizationComplexOpen_mono h) i x.property⟩
  let ea := normalizationRegularCotangentEvaluation hU i x'
  let eb := normalizationRegularCotangentEvaluation hW i x
  intro v hv
  obtain ⟨α, rfl⟩ := hv
  change eb α ∈ ea.range
  let G := KaehlerDifferential.map ℂ ℂ Γ(X, U) Γ(X, W) ∘ KaehlerDifferential.D ℂ Γ(X, U)
  have hα : α ∈ Submodule.span Γ(X, W) (Set.range G) := by
    rw [KaehlerDifferential.span_range_map_derivation_of_isLocalization ℂ Γ(X, U) Γ(X, W)
      (Submonoid.powers r)]
    exact Submodule.mem_top
  induction hα using Submodule.span_induction with
  | mem α hα =>
    obtain ⟨a, rfl⟩ := hα
    refine ⟨KaehlerDifferential.D ℂ Γ(X, U) a, ?_⟩
    have he := congrArg (fun s : holomorphicCotangentSections c (normalizationComplexOpen W) => s.val i x)
      (normalizationAffineSectionDifferential_restrict hU hW h a)
    rw [normalizationRegularCotangentEvaluation_D]
    change _ = eb (KaehlerDifferential.map ℂ ℂ Γ(X, U) Γ(X, W)
      (KaehlerDifferential.D ℂ Γ(X, U) a))
    rw [KaehlerDifferential.map_D]
    change _ = normalizationRegularCotangentEvaluation hW i x (KaehlerDifferential.D ℂ Γ(X, W) (β a))
    rw [normalizationRegularCotangentEvaluation_D]
    exact he
  | zero =>
    rw [map_zero]
    exact ea.range.zero_mem
  | add α γ hα hγ hα' hγ' =>
    rw [map_add]
    exact ea.range.add_mem hα' hγ'
  | smul t α hα hα' =>
    change normalizationRegularCotangentEvaluation hW i x (t • α) ∈ ea.range
    rw [normalizationRegularCotangentEvaluation_smul]
    exact ea.range.smul_mem _ hα'

end

end Uniruledness.AbelianCover
