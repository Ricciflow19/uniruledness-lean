import Uniruledness.AbelianCover.NormalizationComplexZariskiOpens
import Uniruledness.AbelianCover.SeparatedAffineCoverIntersections
import Uniruledness.AppendixA.ToricSeparated

/-!
# Holomorphic sections of affine opens of the normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

local instance sectionBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance sectionBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev V := Fin 3 → ℂ
private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev K := Spec (CommRingCat.of ℂ)

variable {U W : Z.Opens}

private theorem point_range_subset_fromSpec (hU : IsAffineOpen U) (q : normalizationComplexPoints)
    (hq : normalizationComplexPointSupport q ∈ U) :
    range (normalizationComplexPointEquiv.symm q).val ⊆ range hU.fromSpec := by
  rw [hU.range_fromSpec]
  rintro _ ⟨x, rfl⟩
  have hx : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
  rw [hx]
  exact hq

/-- Evaluation of the section ring of an affine open at a complex point of the open. -/
def normalizationAffineOpenEvaluation (hU : IsAffineOpen U) (q : normalizationComplexPoints)
    (hq : normalizationComplexPointSupport q ∈ U) : Γ(Z, U) →+* ℂ :=
  (Spec.preimage (IsOpenImmersion.lift hU.fromSpec (normalizationComplexPointEquiv.symm q).val
    (point_range_subset_fromSpec hU q hq))).hom

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating on the affine open and then including recovers the global scheme point. -/
theorem normalizationAffineOpenEvaluation_spec (hU : IsAffineOpen U) (q : normalizationComplexPoints)
    (hq : normalizationComplexPointSupport q ∈ U) :
    Spec.map (CommRingCat.ofHom (normalizationAffineOpenEvaluation hU q hq)) ≫ hU.fromSpec =
      (normalizationComplexPointEquiv.symm q).val := by
  unfold normalizationAffineOpenEvaluation
  rw [show CommRingCat.ofHom (Spec.preimage _).hom = Spec.preimage _ from rfl, Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation commutes with restriction of affine regular functions. -/
theorem normalizationAffineOpenEvaluation_restrict (hU : IsAffineOpen U) (hW : IsAffineOpen W)
    (hWU : W ≤ U) (q : normalizationComplexPoints) (hq : normalizationComplexPointSupport q ∈ W)
    (r : Γ(Z, U)) :
    normalizationAffineOpenEvaluation hW q hq ((Z.presheaf.map (homOfLE hWU).op) r) =
      normalizationAffineOpenEvaluation hU q (hWU hq) r := by
  let e := CommRingCat.ofHom (normalizationAffineOpenEvaluation hW q hq)
  let ε := CommRingCat.ofHom (normalizationAffineOpenEvaluation hU q (hWU hq))
  let j := Z.presheaf.map (homOfLE hWU).op
  have hEq : Spec.map (j ≫ e) ≫ hU.fromSpec = Spec.map ε ≫ hU.fromSpec := by
    rw [Spec.map_comp, Category.assoc, hU.map_fromSpec hW, normalizationAffineOpenEvaluation_spec,
      normalizationAffineOpenEvaluation_spec]
  exact ConcreteCategory.congr_hom (Spec.map_injective ((cancel_mono hU.fromSpec).mp hEq)) r

/-- The scalar function on ordinary points defined by a regular affine section. -/
def normalizationAffineSectionValue (hU : IsAffineOpen U) (r : Γ(Z, U))
    (q : normalizationComplexPoints) : ℂ := by
  classical
  exact if hq : normalizationComplexPointSupport q ∈ U then normalizationAffineOpenEvaluation hU q hq r else 0

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- An algebraic regular function on an affine open gives a holomorphic
function in every normalization chart at each complex point of the open. -/
theorem normalizationAffineSectionValue_analyticAt
    (hU : IsAffineOpen U) (r : Γ(Z, U)) (C : NormalizationComplexAnalyticChart)
    (z : V) (hz : z ∈ C.chart.target)
    (hUq : normalizationComplexPointSupport (C.chart.symm z) ∈ U) :
    AnalyticAt ℂ (fun v => normalizationAffineSectionValue hU r (C.chart.symm v)) z := by
  let q := C.chart.symm z
  obtain ⟨A, R, j, ev, hAq, hOpen, hEval, hHol⟩ := normalizationComplexPoint_has_affineRegularChart q
  letI := hOpen
  let x := A.chart q
  have hx : x ∈ A.chart.target := A.chart.map_source hAq
  let W := U ⊓ j.opensRange
  letI : IsFinite p := toricKummerCoverMap_isFinite ℂ (hBranchRatio ℂ)
  letI : IsSeparated (toricStructureMap ℂ) := toricStructureMap_separated ℂ
  letI : IsSeparated (p ≫ toricStructureMap ℂ) := inferInstance
  have hAff : IsAffineOpen W :=
    (isAffineHom_diagonal_iff (f := p ≫ toricStructureMap ℂ)).mp inferInstance
      ⊤ (isAffineOpen_top _) U (by simp) j.opensRange (by simp) hU (isAffineOpen_opensRange j)
  have hSub : range hAff.fromSpec ⊆ range j := by
    rw [hAff.range_fromSpec]
    exact fun _ h => h.2
  let J := IsOpenImmersion.lift j hAff.fromSpec hSub
  have hJ : J ≫ j = hAff.fromSpec := IsOpenImmersion.lift_fac _ _ _
  letI : IsOpenImmersion (J ≫ j) := hJ.symm ▸ inferInstanceAs (IsOpenImmersion hAff.fromSpec)
  letI : IsOpenImmersion J := IsOpenImmersion.of_comp J j
  let f := (Spec.preimage J).hom
  have hSpec : Spec.map (CommRingCat.ofHom f) = J := Spec.map_preimage J
  letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom f)) := hSpec.symm ▸ inferInstanceAs (IsOpenImmersion J)
  have hCurve (v : V) (hv : v ∈ A.chart.target)
      (hV : normalizationComplexPointSupport (A.chart.symm v) ∈ U) :
      normalizationComplexPointSupport (A.chart.symm v) ∈ W := by
    refine ⟨hV, ?_⟩
    let s := IsLocalRing.closedPoint ℂ
    refine ⟨Spec.map (CommRingCat.ofHom (ev v)) s, ?_⟩
    exact (congrArg (fun y : K ⟶ Z => y s) (hEval v hv)).symm
  have hFactor (v : V) (hv : v ∈ A.chart.target)
      (hV : normalizationComplexPointSupport (A.chart.symm v) ∈ W) :
      (normalizationAffineOpenEvaluation hAff (A.chart.symm v) hV).comp f = ev v := by
    let e := CommRingCat.ofHom (normalizationAffineOpenEvaluation hAff (A.chart.symm v) hV)
    let J' := CommRingCat.ofHom f
    have hE : Spec.map (J' ≫ e) ≫ j = Spec.map (CommRingCat.ofHom (ev v)) ≫ j := by
      rw [Spec.map_comp, Category.assoc, hSpec, hJ, normalizationAffineOpenEvaluation_spec, hEval v hv]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono j).mp hE))
  have hUx : normalizationComplexPointSupport (A.chart.symm x) ∈ U := by
    rw [A.chart.left_inv hAq]
    exact hUq
  let b := (Z.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op) r
  obtain ⟨F, hF, hEq⟩ := affineOpen_evaluation_has_analyticGerm Γ(Z, W) f ev x (hHol x hx)
    (normalizationAffineOpenEvaluation hAff (A.chart.symm x) (hCurve x hx hUx))
    (hFactor x hx (hCurve x hx hUx)) b
  have hNearU : ∀ᶠ v in 𝓝 x, normalizationComplexPointSupport (A.chart.symm v) ∈ U :=
    (A.chart.symm.continuousAt hx).eventually
      ((normalizationComplexPointSupport_isOpen_preimage U).eventually_mem hUx)
  have hNear : F =ᶠ[𝓝 x] fun v => normalizationAffineSectionValue hU r (A.chart.symm v) := by
    filter_upwards [A.chart.open_target.eventually_mem hx, hNearU, hEq] with v hv hUv hEv
    have hWv := hCurve v hv hUv
    rw [normalizationAffineSectionValue, dite_eq_left hUv]
    exact (hEv _ (hFactor v hv hWv)).trans
      (normalizationAffineOpenEvaluation_restrict hU hAff inf_le_left _ hWv r)
  have hF' := hF.congr hNear
  have hChange : AnalyticAt ℂ (fun v => A.chart (C.chart.symm v)) z :=
    C.transition_analyticAt A z hz hAq
  have hComp := AnalyticAt.comp (f := fun v : V => A.chart (C.chart.symm v))
    (g := fun v : V => normalizationAffineSectionValue hU r (A.chart.symm v)) hF' hChange
  apply hComp.congr
  filter_upwards [((C.chart.symm.continuousAt hz).eventually (A.chart.open_source.eventually_mem hAq))] with v hv
  change normalizationAffineSectionValue hU r (A.chart.symm (A.chart (C.chart.symm v))) = _
  rw [A.chart.left_inv hv]

end

end Uniruledness.AbelianCover
