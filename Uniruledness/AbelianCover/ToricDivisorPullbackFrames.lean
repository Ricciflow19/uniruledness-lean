import Uniruledness.AbelianCover.ToricMonomialGlobalSections
import Uniruledness.AbelianCover.AffinePullbackSectionGerms
import Uniruledness.AbelianCover.ToricPulledBackSectionCartier

/-!
# The inherited explicit divisor frames on a genuine pulled-back toric line
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] {S : Scheme.{u}} [IsIntegral S]
    (g : S ⟶ toricScheme K) (d : InvariantDivisor)

private abbrev M := cocycleGluedModule K (divisorUnitCocycle K d)

local instance divisorFrameChartImmersion (j : MaximalChart) :
    IsOpenImmersion (maximalChartInclusion K j) := maximalChartInclusion_isOpenImmersion K j

local instance divisorFrameNonempty (i : ToricNonemptyPullbackChart K g) :
    Nonempty (toricNonemptyPullbackOpen K g i) := i.property

/-- The pulled-back frame of the specific invariant divisor cocycle. -/
def toricDivisorPullbackFrame (i : ToricNonemptyPullbackChart K g) :
    SchemeLineFrame ((Scheme.Modules.pullback g).obj (M K d)) (toricNonemptyPullbackOpen K g i) :=
  schemeLineFramePullback g (M K d) (toricMaximalChartOpen K i.val)
    (schemeLineTrivializationOfSubopen (M K d) (maximalChartInclusion K i.val)
      (cocycleGluedModuleChartFrames K (divisorUnitCocycle K d) i.val) (toricMaximalChartOpen K i.val) le_rfl)

variable (s : Γ(M K d,⊤))

/-- Cartier equations written in the explicit pulled-back divisor frames. -/
def toricDivisorPullbackCartier (hs : schemeGlobalSectionPullback g (M K d) s ≠ 0) :
    RationalCartierEquations S (ToricNonemptyPullbackChart K g) :=
  @framedGlobalSectionCartier S _ _ _ (toricNonemptyPullbackOpen K g) (toricDivisorPullbackFrame K g d)
    (toricNonemptyPullbackOpen_cover K g) (fun i => i.property) (schemeGlobalSectionPullback g (M K d) s) hs

variable {B : CommRingCat.{u}} (l : Spec B ⟶ S) [IsOpenImmersion l] [Nonempty (Spec B)]
    (i : ToricNonemptyPullbackChart K g)
    (r : CommRingCat.of (ChartRing K (chartFacets i.val)) ⟶ B)
    (hComp : l ≫ g = Spec.map r ≫ maximalChartInclusion K i.val)
    (h : ⊤ ≤ l ⁻¹ᵁ toricNonemptyPullbackOpen K g i)

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
include hComp in
/-- Evaluation of the actual section coefficient on a source affine
chart is obtained by applying its ring map to the original explicit
cocycle section coordinate. -/
theorem toricDivisorPullbackFrame_coordinate :
    (Scheme.ΓSpecIso B).hom (l.appLE (toricNonemptyPullbackOpen K g i) ⊤ h
      (lineFrameGlobalCoefficient (toricDivisorPullbackFrame K g d i)
        (schemeGlobalSectionPullback g (M K d) s))) =
      r (maximalChartSectionCoordinate K (cocycleGluedModuleChartFrames K (divisorUnitCocycle K d)) s i.val) := by
  let j := maximalChartInclusion K i.val
  let E := cocycleGluedModuleChartFrames K (divisorUnitCocycle K d) i.val
  let U := j.opensRange
  let e := schemeLineTrivializationOfSubopen (M K d) j E U le_rfl
  have h' : ⊤ ≤ l ⁻¹ᵁ (g ⁻¹ᵁ j.opensRange) := h
  change (Scheme.ΓSpecIso B).hom (l.appLE (g ⁻¹ᵁ j.opensRange) ⊤ h'
    (lineFrameGlobalCoefficient (schemeLineFramePullback g (M K d) j.opensRange e)
      (schemeGlobalSectionPullback g (M K d) s))) = _
  rw [lineFrameGlobalCoefficient_pullback]
  exact (affinePullbackSection_evaluation l g j r hComp _ h').trans
    (congrArg r (affineLineFrameSectionCoordinate j (M K d) E s))

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
include hComp h in
/-- A nonzero affine section coefficient certifies that the genuine
pulled-back global section is nonzero. -/
theorem toricDivisorPullbackSection_ne_zero
    (hr : r (maximalChartSectionCoordinate K (cocycleGluedModuleChartFrames K (divisorUnitCocycle K d)) s i.val) ≠ 0) :
    schemeGlobalSectionPullback g (M K d) s ≠ 0 := by
  intro hZero
  have hCoord := toricDivisorPullbackFrame_coordinate K g d s l i r hComp h
  rw [hZero,lineFrameGlobalCoefficient_zero,map_zero,map_zero] at hCoord
  exact hr hCoord.symm

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
include hComp h in
/-- The explicit Cartier equation in the function field is the
image of the affine coordinate of the pulled-back section. -/
theorem toricDivisorPullbackCartier_equation_affine
    (hs : schemeGlobalSectionPullback g (M K d) s ≠ 0) :
    ((toricDivisorPullbackCartier K g d s hs).equation i : S.functionField) =
      affineChartFunctionFieldMap l
        (r (maximalChartSectionCoordinate K (cocycleGluedModuleChartFrames K (divisorUnitCocycle K d)) s i.val)) := by
  unfold toricDivisorPullbackCartier
  rw [framedGlobalSectionCartier_equation_eq_coefficient]
  rw [← affineChartFunctionFieldMap_evaluation l (toricNonemptyPullbackOpen K g i) h,
    toricDivisorPullbackFrame_coordinate K g d s l i r hComp h]

variable [IsNoetherian S]

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- When the divisor is a nef basis representative, its explicit
Cartier cycle equals the cycle used by the intrinsic intersection. -/
theorem toricNefBasisPullbackCartier_eq_explicit (k : Fin 3)
    (t : Γ((toricNefBasisAlgebraicLine K k).toModule,⊤))
    (ht : schemeGlobalSectionPullback g (toricNefBasisAlgebraicLine K k).toModule t ≠ 0) :
    (toricPulledBackSectionCartier K g (toricNefBasisAlgebraicLine K k) t ht).toWeilDivisor =
      (toricDivisorPullbackCartier K g (toricNefBasisDivisor k) t ht).toWeilDivisor := by
  exact framedGlobalSectionCartier_toWeilDivisor_eq_of_cover
    (toricNonemptyPullbackOpen K g) (toricPulledBackChartFrame K g (toricNefBasisAlgebraicLine K k))
    (toricNonemptyPullbackOpen_cover K g)
    (toricNonemptyPullbackOpen K g) (toricDivisorPullbackFrame K g (toricNefBasisDivisor k))
    (toricNonemptyPullbackOpen_cover K g) (schemeGlobalSectionPullback g (toricNefBasisAlgebraicLine K k).toModule t) ht

end

end Uniruledness.AbelianCover
