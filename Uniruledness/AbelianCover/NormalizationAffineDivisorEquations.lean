import Uniruledness.AbelianCover.ClosedSubschemeIdealModuleFrames
import Uniruledness.AbelianCover.SchemeLineFrames
import Uniruledness.AbelianCover.NormalizationAffinePrincipalDivisor
import Uniruledness.AbelianCover.NormalizationAnalyticAffineTransitions

/-!
# The evaluated equations of framed divisors
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

local instance divisorEquationBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance divisorEquationBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)

variable (D : Z.IdealSheafData) {U : Z.Opens} (hU : IsAffineOpen U)

/-- The defining equation furnished by a frame of the ideal module. -/
def normalizationIdealFrameEquation (E : SchemeLineFrame (closedSubschemeIdealModule D) U) : Γ(Z, U) :=
  (closedSubschemeIdealModuleSections D ⟨U, hU⟩ E.sectionValue).val

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The image of an ideal frame generates the ideal of the affine open. -/
theorem normalizationIdealFrameEquation_span (E : SchemeLineFrame (closedSubschemeIdealModule D) U) :
    D.ideal ⟨U, hU⟩ = Ideal.span {normalizationIdealFrameEquation D hU E} := by
  let e := closedSubschemeIdealModuleSections D ⟨U, hU⟩
  have hGen : Function.Surjective (fun a : Γ(Z, U) => a • E.sectionValue) := by
    have h := (E.isGenerator U le_rfl).surjective
    simpa [moduleSectionRestriction] using h
  apply le_antisymm
  · intro r hr
    obtain ⟨a, ha⟩ := hGen (e.symm ⟨r, hr⟩)
    have h := congrArg Subtype.val ((congrArg e ha).trans (e.apply_symm_apply ⟨r, hr⟩))
    rw [map_smul] at h
    change a * normalizationIdealFrameEquation D hU E = r at h
    exact Ideal.mem_span_singleton.mpr ⟨a, h.symm.trans (mul_comm _ _)⟩
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (e E.sectionValue).property)

/-- The holomorphic equation of a framed ideal vanishes exactly on the
complex points of the ideal's algebraic support. -/
theorem normalizationIdealFrameEquation_vanishes_iff
    (E : SchemeLineFrame (closedSubschemeIdealModule D) U)
    (q : normalizationComplexPoints) (hq : normalizationComplexPointSupport q ∈ U) :
    normalizationAffineSectionValue hU (normalizationIdealFrameEquation D hU E) q = 0 ↔
      normalizationComplexPointSupport q ∈ D.support :=
  normalizationAffinePrincipalSection_vanishes_iff D hU _ (normalizationIdealFrameEquation_span D hU E) q hq

section Pair

variable {T : Type} [DecidableEq T] (U : T → Z.Opens)
  (hAff : ∀ J : Finset T, J.Nonempty → IsAffineOpen (J.inf U))
  (E : ∀ i, SchemeLineFrame (closedSubschemeIdealModule D) (U i))

private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ) ≫ toricStructureMap ℂ

include hAff in
private theorem singletonChartAffine (i : T) : IsAffineOpen (U i) := by
  simpa only [Finset.inf_singleton] using hAff {i} (Finset.singleton_nonempty i)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The local equations supplied by ideal frames transform by the
evaluated divisor line's algebraic transition unit. -/
theorem normalizationIdealFrameEquation_pair (i j : T) :
    let r (i : T) := normalizationIdealFrameEquation D (singletonChartAffine U hAff i) (E i)
    let t := schemeLineFrameTransitions (closedSubschemeIdealModule D) U E ℂ p
    affineLinePairRestriction U i j j (by simp) (r j) =
      (show Γ(Z, ({i, j} : Finset T).inf U) from (t.unit i j).val) *
        affineLinePairRestriction U i j i (by simp) (r i) := by
  let P : Finset T := {i, j}
  let M := closedSubschemeIdealModule D
  let S := kernel.ι (pushforwardUnitMap D.subschemeι)
  let a : Γ(Z, P.inf U) := (schemeLineFrameTransitions M U E ℂ p).unit i j |>.val
  let r (i : T) := normalizationIdealFrameEquation D (singletonChartAffine U hAff i) (E i)
  let hi : P.inf U ≤ U i := Finset.inf_le (by simp [P])
  let hj : P.inf U ≤ U j := Finset.inf_le (by simp [P])
  have h := schemeLineFrameTransitions_unit_smul M U E ℂ p i j
  change a • moduleSectionRestriction M hi (E i).sectionValue =
    moduleSectionRestriction M hj (E j).sectionValue at h
  have hMap := congrArg (fun x : Γ(M, P.inf U) => S.app (P.inf U) x) h
  have hR (k : T) (hP : P.inf U ≤ U k) :
      S.app (P.inf U) (moduleSectionRestriction M hP (E k).sectionValue) =
        Z.presheaf.map (homOfLE hP).op (r k) := by
    have hNatur := ConcreteCategory.congr_hom (S.mapPresheaf.naturality (homOfLE hP).op) (E k).sectionValue
    exact hNatur
  rw [Scheme.Modules.Hom.app_smul, hR i hi, hR j hj] at hMap
  exact hMap.symm

/-- The canonical section of a framed divisor line in analytic coordinates. -/
def normalizationAnalyticIdealDivisorSection (A : T → NormalizationComplexAnalyticChart)
    (hSub : ∀ i q, q ∈ (A i).chart.source → normalizationComplexPointSupport q ∈ U i) :
    ChartHolomorphicLineSection (fun i => (A i).chart)
      (normalizationAnalyticAffineLineTransition U hAff A
        (schemeLineFrameTransitions (closedSubschemeIdealModule D) U E ℂ p)) :=
  normalizationAnalyticAffineLineSection U hAff A hSub _
    (fun i => normalizationIdealFrameEquation D (singletonChartAffine U hAff i) (E i))
    (normalizationIdealFrameEquation_pair D U hAff E)

set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical analytic section vanishes precisely at the complex
points of the framed ideal's support. -/
theorem normalizationAnalyticIdealDivisorSection_zero_iff (A : T → NormalizationComplexAnalyticChart)
    (hSub : ∀ i q, q ∈ (A i).chart.source → normalizationComplexPointSupport q ∈ U i)
    (i : T) (q : normalizationComplexPoints) (hq : q ∈ (A i).chart.source) :
    (normalizationAnalyticIdealDivisorSection D U hAff E A hSub).coefficient i ((A i).chart q) = 0 ↔
      normalizationComplexPointSupport q ∈ D.support := by
  change normalizationAffineSectionValue (singletonChartAffine U hAff i)
    (normalizationIdealFrameEquation D (singletonChartAffine U hAff i) (E i))
    ((A i).chart.symm ((A i).chart q)) = 0 ↔ _
  rw [(A i).chart.left_inv hq]
  exact normalizationIdealFrameEquation_vanishes_iff D (singletonChartAffine U hAff i) (E i) q (hSub i q hq)

end Pair

end

end Uniruledness.AbelianCover
