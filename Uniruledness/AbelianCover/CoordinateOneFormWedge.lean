import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Tactic.FinCases

/-!
# Wedge products with one- and two-forms in real coordinates
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap ContinuousLinearMap
open scoped BigOperators ContDiff

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private abbrev Form (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) :=
  V [⋀^Fin n]→L[ℝ] ℝ

local instance formOperatorTopology {n : ℕ} : TopologicalSpace (E →L[ℝ] Form E n) :=
  ContinuousLinearMap.topologicalSpace

local instance formOperatorNorm {n : ℕ} : NormedAddCommGroup (E →L[ℝ] Form E n) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance formOperatorTopologicalAddGroup {n : ℕ} :
    IsTopologicalAddGroup (E →L[ℝ] Form E n) :=
  ContinuousLinearMap.isTopologicalAddGroup

local instance formOperatorContinuousAdd {n : ℕ} :
    ContinuousAdd (E →L[ℝ] Form E n) :=
  (formOperatorTopologicalAddGroup : IsTopologicalAddGroup (E →L[ℝ] Form E n)).toContinuousAdd

local instance formOperatorContinuousNeg {n : ℕ} :
    ContinuousNeg (E →L[ℝ] Form E n) :=
  (formOperatorTopologicalAddGroup : IsTopologicalAddGroup (E →L[ℝ] Form E n)).toContinuousNeg

/-- The wedge product of a one-form and an alternating form. -/
def coordinateWedgeOne {n : ℕ} (θ : E →L[ℝ] ℝ) (β : Form E n) : Form E (n + 1) :=
  alternatizeUncurryFin (θ.smulRight β)

/-- Composing tangent vectors with a linear map commutes with wedging
a one-form and an alternating form. -/
theorem coordinateWedgeOne_pullback {n : ℕ} (A : E →L[ℝ] F)
    (θ : F →L[ℝ] ℝ) (β : Form F n) :
    coordinateWedgeOne (θ.comp A) (β.compContinuousLinearMap A) =
      (coordinateWedgeOne θ β).compContinuousLinearMap A := by
  ext v
  simp only [coordinateWedgeOne, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    alternatizeUncurryFin_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply]
  rfl

section SmoothWedge

attribute [local instance 1001] NormedAddCommGroup.toSeminormedAddCommGroup NormedSpace.toModule

/-- The wedge of two smooth coordinate forms is smooth. -/
theorem coordinateWedgeOne_contDiffOn {n : ℕ} {r : ℕ∞ω} {U : Set E}
    {θ : E → E →L[ℝ] ℝ} {β : E → Form E n}
    (hθ : ContDiffOn ℝ r θ U) (hβ : ContDiffOn ℝ r β U) :
    ContDiffOn ℝ r (fun x => coordinateWedgeOne (θ x) (β x)) U := by
  let P : ((E →L[ℝ] ℝ) × Form E n) → E →L[ℝ] Form E n := fun p => p.1.smulRight p.2
  have hP : IsBoundedBilinearMap ℝ P := isBoundedBilinearMap_smulRight
  have h : ContDiffOn ℝ r (fun x => (θ x).smulRight (β x)) U :=
    hP.contDiff.comp_contDiffOn (hθ.prodMk hβ)
  exact (alternatizeUncurryFinCLM ℝ E ℝ).contDiff.comp_contDiffOn h

end SmoothWedge

private def oneFormIso : (E →L[ℝ] ℝ) ≃ₗᵢ[ℝ] Form E 1 :=
  ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)

private def curryTwoForm (η : Form E 2) : E →L[ℝ] E →L[ℝ] ℝ :=
  oneFormIso.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp η.curryLeft

private theorem curryTwoForm_apply (η : Form E 2) (u v : E) :
    curryTwoForm η u v = η ![u, v] := by
  change (η.curryLeft u) (fun _ => v) = _
  rw [curryLeft_apply_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

private def twiceAlternatize {n : ℕ} (D : E →L[ℝ] E →L[ℝ] Form E n) : Form E (n + 2) :=
  alternatizeUncurryFin ((alternatizeUncurryFinCLM ℝ E ℝ).comp D)

private theorem twiceAlternatize_add {n : ℕ} (D B : E →L[ℝ] E →L[ℝ] Form E n) :
    twiceAlternatize (D + B) = twiceAlternatize D + twiceAlternatize B := by
  simp only [twiceAlternatize, ← alternatizeUncurryFinCLM_apply, ContinuousLinearMap.comp_add, map_add]

private theorem twiceAlternatize_sub {n : ℕ} (D B : E →L[ℝ] E →L[ℝ] Form E n) :
    twiceAlternatize (D - B) = twiceAlternatize D - twiceAlternatize B := by
  simp only [twiceAlternatize, ← alternatizeUncurryFinCLM_apply, ContinuousLinearMap.comp_sub, map_sub]

private theorem twiceAlternatize_flip {n : ℕ} (D : E →L[ℝ] E →L[ℝ] Form E n) :
    twiceAlternatize D.flip = -twiceAlternatize D := by
  have h : twiceAlternatize (D + D.flip) = 0 :=
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric (fun u v => by
      change D u v + D v u = D v u + D u v
      exact add_comm _ _)
  rw [twiceAlternatize_add] at h
  exact eq_neg_of_add_eq_zero_right h

private def multiplyCovector {n : ℕ} (β : Form E n) :
    (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] Form E n := by
  let B : (E →L[ℝ] ℝ) →L[ℝ] Form E n →L[ℝ] E →L[ℝ] Form E n :=
    ContinuousLinearMap.smulRightL ℝ E (Form E n)
  exact B.flip β

/-- The usual wedge product of a two-form and an alternating form.
The factor one half counts each pair of slots once. -/
def coordinateWedgeTwo {n : ℕ} (η : Form E 2) (β : Form E n) : Form E (n + 2) :=
  (2 : ℝ)⁻¹ • twiceAlternatize ((multiplyCovector β).comp (curryTwoForm η))

private theorem multiplyCovector_apply {n : ℕ} (β : Form E n) (θ : E →L[ℝ] ℝ) (u : E) :
    multiplyCovector β θ u = θ u • β := rfl

/-- The two-form wedge product commutes with linear pullback. -/
theorem coordinateWedgeTwo_pullback {n : ℕ} (A : E →L[ℝ] F)
    (η : Form F 2) (β : Form F n) :
    coordinateWedgeTwo (η.compContinuousLinearMap A) (β.compContinuousLinearMap A) =
      (coordinateWedgeTwo η β).compContinuousLinearMap A := by
  have hVec (u v : E) : A ∘ ![u, v] = ![A u, A v] := by
    funext i
    fin_cases i <;> rfl
  ext v
  simp only [coordinateWedgeTwo, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, twiceAlternatize, alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply,
    ContinuousLinearMap.comp_apply, multiplyCovector_apply, curryTwoForm_apply, hVec]
  rfl

private theorem curryTwoForm_extDeriv_oneForm (θ : E → E →L[ℝ] ℝ) (x : E)
    (hθ : DifferentiableAt ℝ θ x) :
    curryTwoForm (extDeriv (fun y => oneFormIso (θ y)) x) =
      fderiv ℝ θ x - (fderiv ℝ θ x).flip := by
  let L : (E →L[ℝ] ℝ) →L[ℝ] Form E 1 := oneFormIso.toContinuousLinearEquiv.toContinuousLinearMap
  have h := L.hasFDerivAt.comp x hθ.hasFDerivAt
  change HasFDerivAt (fun y => oneFormIso (θ y)) _ x at h
  ext u v
  have h0 : (0 : Fin 2).removeNth ![u, v] = fun _ => v := by
    funext j
    fin_cases j
    rfl
  have h1 : (1 : Fin 2).removeNth ![u, v] = fun _ => u := by
    funext j
    fin_cases j
    rfl
  rw [curryTwoForm_apply, extDeriv, h.fderiv, alternatizeUncurryFin_apply, Fin.sum_univ_two, h0, h1]
  change (-1 : ℤ) ^ (0 : ℕ) • (fderiv ℝ θ x u v) +
      (-1 : ℤ) ^ (1 : ℕ) • (fderiv ℝ θ x v u) = fderiv ℝ θ x u v - fderiv ℝ θ x v u
  simp [sub_eq_add_neg]

/-- Wedging the exterior derivative of a one-form amounts to alternating
the derivative of its coefficient map against the second factor. -/
private theorem coordinateWedgeTwo_extDeriv_oneForm {n : ℕ} (θ : E → E →L[ℝ] ℝ)
    (β : Form E n) (x : E) (hθ : DifferentiableAt ℝ θ x) :
    coordinateWedgeTwo (extDeriv (fun y => ofSubsingleton ℝ E ℝ 0 (θ y)) x) β =
      twiceAlternatize ((multiplyCovector β).comp (fderiv ℝ θ x)) := by
  change coordinateWedgeTwo (extDeriv (fun y => oneFormIso (θ y)) x) β = _
  unfold coordinateWedgeTwo
  rw [curryTwoForm_extDeriv_oneForm θ x hθ, ContinuousLinearMap.comp_sub, twiceAlternatize_sub]
  have hComm : (multiplyCovector β).comp (fderiv ℝ θ x).flip =
      ((multiplyCovector β).comp (fderiv ℝ θ x)).flip := by
    ext u v
    rfl
  rw [hComm, twiceAlternatize_flip, sub_neg_eq_add, ← two_smul ℝ _,
    smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

section DifferentiateWedge

attribute [local instance 1001] NormedAddCommGroup.toSeminormedAddCommGroup NormedSpace.toModule

set_option backward.isDefEq.respectTransparency false in
/-- The exterior derivative of a one-form wedge obeys the graded
Leibniz rule with the negative sign on the second derivative term. -/
theorem extDeriv_coordinateWedgeOne {n : ℕ} (θ : E → E →L[ℝ] ℝ)
    (β : E → Form E n) (x : E) (hθ : DifferentiableAt ℝ θ x)
    (hβ : DifferentiableAt ℝ β x) :
    extDeriv (fun y => coordinateWedgeOne (θ y) (β y)) x =
      coordinateWedgeTwo (extDeriv (fun y => ofSubsingleton ℝ E ℝ 0 (θ y)) x) (β x) -
        coordinateWedgeOne (θ x) (extDeriv β x) := by
  let M : (E →L[ℝ] ℝ) →L[ℝ] Form E n →L[ℝ] E →L[ℝ] Form E n :=
    ContinuousLinearMap.smulRightL ℝ E (Form E n)
  let L : (E →L[ℝ] Form E n) →L[ℝ] Form E (n + 1) := alternatizeUncurryFinCLM ℝ E ℝ
  let T : E →L[ℝ] E →L[ℝ] Form E n := (multiplyCovector (β x)).comp (fderiv ℝ θ x)
  let S : E →L[ℝ] E →L[ℝ] Form E n := (M (θ x)).comp (fderiv ℝ β x)
  let P : ((E →L[ℝ] ℝ) × Form E n) → E →L[ℝ] Form E n := fun p => p.1.smulRight p.2
  have hP : IsBoundedBilinearMap ℝ P := isBoundedBilinearMap_smulRight
  have hPDeriv : HasFDerivAt P (hP.deriv (θ x, β x)) (θ x, β x) := hP.hasFDerivAt _
  have hRaw := hPDeriv.comp x (hθ.hasFDerivAt.prodMk hβ.hasFDerivAt)
  have hProd : HasFDerivAt (fun y => (θ y).smulRight (β y)) (S + T) x := by
    apply hRaw.congr_fderiv
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change (hP.deriv (θ x, β x) (fderiv ℝ θ x u, fderiv ℝ β x u)) v = _
    rw [hP.deriv_apply]
    rfl
  have hW : HasFDerivAt (fun y => coordinateWedgeOne (θ y) (β y)) (L.comp (S + T)) x :=
    L.hasFDerivAt.comp x hProd
  have hSecond : coordinateWedgeOne (θ x) (extDeriv β x) = twiceAlternatize S.flip := by
    unfold coordinateWedgeOne twiceAlternatize
    congr 1
    apply ContinuousLinearMap.ext
    intro u
    change θ x u • L (fderiv ℝ β x) = L (θ x u • fderiv ℝ β x)
    rw [map_smul]
  rw [coordinateWedgeTwo_extDeriv_oneForm θ (β x) x hθ, hSecond, twiceAlternatize_flip]
  unfold extDeriv
  rw [hW.fderiv]
  change twiceAlternatize (S + T) = twiceAlternatize T - -twiceAlternatize S
  rw [twiceAlternatize_add, sub_neg_eq_add]
  exact add_comm _ _

end DifferentiateWedge

/-- A closed second factor makes the wedge with the derivative of
a one-form exact. -/
theorem extDeriv_coordinateWedgeOne_of_closed {n : ℕ} (θ : E → E →L[ℝ] ℝ)
    (β : E → Form E n) (x : E) (hθ : DifferentiableAt ℝ θ x)
    (hβ : DifferentiableAt ℝ β x) (hClosed : extDeriv β x = 0) :
    extDeriv (fun y => coordinateWedgeOne (θ y) (β y)) x =
      coordinateWedgeTwo (extDeriv (fun y => ofSubsingleton ℝ E ℝ 0 (θ y)) x) (β x) := by
  rw [extDeriv_coordinateWedgeOne θ β x hθ hβ, hClosed]
  have hZero : coordinateWedgeOne (θ x) (0 : Form E (n + 1)) = 0 := by
    unfold coordinateWedgeOne
    rw [← alternatizeUncurryFinCLM_apply]
    change (alternatizeUncurryFinCLM ℝ E ℝ) (ContinuousLinearMap.smulRightL ℝ E (Form E (n + 1)) (θ x) 0) = 0
    rw [_root_.map_zero, _root_.map_zero]
  rw [hZero, sub_zero]

end

end Uniruledness.AbelianCover
