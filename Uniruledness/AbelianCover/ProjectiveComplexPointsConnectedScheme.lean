import Uniruledness.AbelianCover.NormalizationCompactComplexPoints
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Connectedness of a projective scheme from its ordinary complex points
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Topology Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

variable (I : Type) [Fintype I] [DecidableEq I]
private abbrev C := Spec (CommRingCat.of ℂ)
private abbrev Y := polynomialProjectiveSpace I ℂ
private abbrev pY := polynomialProjectiveStructureMap I ℂ
private abbrev c0 : C := IsLocalRing.closedPoint ℂ

variable {X : Scheme.{0}} (f : X ⟶ C) (e : X ⟶ Y I) [IsClosedImmersion e]
variable (he : e ≫ pY I = f)

private def projectivePointLift (q : projectiveComplexPointImage I e) : C ⟶ X :=
  Classical.choose q.property

private theorem projectivePointLift_comp (q : projectiveComplexPointImage I e) :
    projectivePointLift I e q ≫ e = complexProjectiveSchemePoint I q.val :=
  Classical.choose_spec q.property

include he in
private theorem projectivePointLift_over_ground (q : projectiveComplexPointImage I e) :
    projectivePointLift I e q ≫ f = 𝟙 C := by
  rw [← he, ← Category.assoc, projectivePointLift_comp]
  exact complexProjectiveSchemePoint_over_ground I q.val

/-- Evaluation of an ordinary complex projective point at the unique
point of the ground scheme. -/
def projectiveComplexPointEvaluation (q : projectiveComplexPointImage I e) : X :=
  projectivePointLift I e q c0

variable [LocallyOfFiniteType f]

include f he in
private theorem projectiveComplexPointEvaluation_mem_closedPoints (q : projectiveComplexPointImage I e) :
    projectiveComplexPointEvaluation I e q ∈ closedPoints X := by
  let p : complexSchemePoints f := ⟨projectivePointLift I e q,
    projectivePointLift_over_ground I f e he q⟩
  have hp := (pointEquivClosedPoint f p).property
  rw [pointEquivClosedPoint_apply_coe] at hp
  exact hp

private theorem groundPoint_eq_of_apply_eq {p q : C ⟶ X}
    (hp : p ≫ f = 𝟙 C) (hq : q ≫ f = 𝟙 C) (h : p c0 = q c0) : p = q := by
  let P : complexSchemePoints f := ⟨p,hp⟩
  let Q : complexSchemePoints f := ⟨q,hq⟩
  have hEq : pointEquivClosedPoint f P = pointEquivClosedPoint f Q := by
    apply Subtype.ext
    rw [pointEquivClosedPoint_apply_coe, pointEquivClosedPoint_apply_coe]
    exact h
  exact congrArg Subtype.val ((pointEquivClosedPoint f).injective hEq)

include f he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Zariski points obtained by evaluating the usual complex points
are exactly the closed points of the finite-type scheme. -/
theorem projectiveComplexPointEvaluation_range :
    range (projectiveComplexPointEvaluation I e) = closedPoints X := by
  apply Subset.antisymm
  · rintro _ ⟨q,rfl⟩
    exact projectiveComplexPointEvaluation_mem_closedPoints I f e he q
  · intro x hx
    let p := pointOfClosedPoint f x hx
    have hp : p ≫ f = 𝟙 C := pointOfClosedPoint_comp f x hx
    let r : complexSchemePoints (pY I) := ⟨p ≫ e, by rw [Category.assoc, he, hp]⟩
    let q := (complexProjectiveSchemePointsEquiv I).symm r
    have hq : complexProjectiveSchemePoint I q = p ≫ e :=
      congrArg Subtype.val ((complexProjectiveSchemePointsEquiv I).apply_symm_apply r)
    let Q : projectiveComplexPointImage I e := ⟨q,p,hq.symm⟩
    have hLift : projectivePointLift I e Q = p :=
      (cancel_mono e).mp ((projectivePointLift_comp I e Q).trans hq)
    refine ⟨Q,?_⟩
    change projectivePointLift I e Q c0 = x
    rw [hLift]
    exact pointOfClosedPoint_apply f x hx c0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary complex-point topology maps continuously to the
Zariski topology of the projective scheme. -/
theorem projectiveComplexPointEvaluation_continuous :
    Continuous (projectiveComplexPointEvaluation I e) := by
  apply continuous_iff_isClosed.mpr
  intro S hS
  let D := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨S,hS⟩
  let i := D.subschemeι
  letI : IsClosedImmersion i := inferInstance
  letI : LocallyOfFiniteType (i ≫ f) := inferInstance
  have hRange : range i = S := (D.range_subschemeι).trans
    (Scheme.IdealSheafData.coe_support_vanishingIdeal ⟨S,hS⟩)
  have hEq : (projectiveComplexPointEvaluation I e) ⁻¹' S =
      (Subtype.val : projectiveComplexPointImage I e → ℙ ℂ (I → ℂ)) ⁻¹'
        projectiveComplexPointImage I (i ≫ e) := by
    ext q
    constructor
    · intro hq
      obtain ⟨y,hy⟩ := (show projectiveComplexPointEvaluation I e q ∈ range i from hRange.symm ▸ hq)
      have hxClosed : IsClosed {projectiveComplexPointEvaluation I e q} :=
        projectiveComplexPointEvaluation_mem_closedPoints I f e he q
      have hyClosed : IsClosed {y} := by
        have hPre : i ⁻¹' {projectiveComplexPointEvaluation I e q} = {y} := by
          ext z
          change i z = projectiveComplexPointEvaluation I e q ↔ z = y
          rw [← hy]
          exact (i.isClosedEmbedding.isEmbedding.injective).eq_iff
        rw [← hPre]
        exact hxClosed.preimage i.continuous
      let p := pointOfClosedPoint (i ≫ f) y hyClosed
      have hp : p ≫ (i ≫ f) = 𝟙 C := pointOfClosedPoint_comp _ _ _
      have hpX : (p ≫ i) ≫ f = 𝟙 C := by rw [Category.assoc, hp]
      have hEval : (p ≫ i) c0 = projectivePointLift I e q c0 := by
        rw [Scheme.Hom.comp_apply, pointOfClosedPoint_apply]
        exact hy
      have hLift : p ≫ i = projectivePointLift I e q :=
        groundPoint_eq_of_apply_eq f hpX (projectivePointLift_over_ground I f e he q) hEval
      exact ⟨p,by rw [← Category.assoc, hLift, projectivePointLift_comp]⟩
    · rintro ⟨p,hp⟩
      have hLift : p ≫ i = projectivePointLift I e q := (cancel_mono e).mp (by
        rw [Category.assoc, hp, projectivePointLift_comp])
      have hEval : projectiveComplexPointEvaluation I e q = i (p c0) := by
        change projectivePointLift I e q c0 = _
        rw [← hLift, Scheme.Hom.comp_apply]
      change projectiveComplexPointEvaluation I e q ∈ S
      rw [hEval, ← hRange]
      exact ⟨p c0,rfl⟩
  rw [hEq]
  exact (projectiveComplexPointImage_isClosed I (i ≫ e)).preimage continuous_subtype_val

/-- Connected ordinary complex points force the finite-type
projective scheme itself to be connected. -/
theorem projectiveScheme_connectedSpace_of_complexPoints
    [ConnectedSpace (projectiveComplexPointImage I e)] : ConnectedSpace X := by
  letI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hConnected : _root_.IsConnected (range (projectiveComplexPointEvaluation I e)) := by
    rw [← image_univ]
    exact isConnected_univ.image _ (projectiveComplexPointEvaluation_continuous I f e he).continuousOn
  rw [projectiveComplexPointEvaluation_range I f e he] at hConnected
  apply connectedSpace_iff_univ.mpr
  rw [← closure_closedPoints (X := X)]
  exact hConnected.closure

end

end Uniruledness.AbelianCover
