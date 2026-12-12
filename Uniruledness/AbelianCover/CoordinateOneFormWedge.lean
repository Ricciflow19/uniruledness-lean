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

/-- The one-form wedge is additive in its covector. -/
theorem coordinateWedgeOne_add_left {n : ℕ} (θ φ : E →L[ℝ] ℝ) (β : Form E n) :
    coordinateWedgeOne (θ + φ) β = coordinateWedgeOne θ β + coordinateWedgeOne φ β := by
  rw [coordinateWedgeOne, coordinateWedgeOne, coordinateWedgeOne, ← alternatizeUncurryFin_add]
  congr 1
  ext u v
  simp [ContinuousLinearMap.smulRight_apply, add_smul]

/-- The one-form wedge is homogeneous in its covector. -/
theorem coordinateWedgeOne_smul_left {n : ℕ} (c : ℝ) (θ : E →L[ℝ] ℝ) (β : Form E n) :
    coordinateWedgeOne (c • θ) β = c • coordinateWedgeOne θ β := by
  rw [coordinateWedgeOne, coordinateWedgeOne, ← alternatizeUncurryFin_smul]
  congr 1
  ext u v
  simp [ContinuousLinearMap.smulRight_apply, smul_smul, smul_eq_mul]

/-- The one-form wedge is additive in the second factor. -/
theorem coordinateWedgeOne_add_right {n : ℕ} (θ : E →L[ℝ] ℝ) (β γ : Form E n) :
    coordinateWedgeOne θ (β + γ) = coordinateWedgeOne θ β + coordinateWedgeOne θ γ := by
  rw [coordinateWedgeOne, coordinateWedgeOne, coordinateWedgeOne, ← alternatizeUncurryFin_add]
  congr 1
  ext u v
  simp [ContinuousLinearMap.smulRight_apply, smul_add]

/-- The one-form wedge is homogeneous in the second factor. -/
theorem coordinateWedgeOne_smul_right {n : ℕ} (c : ℝ) (θ : E →L[ℝ] ℝ) (β : Form E n) :
    coordinateWedgeOne θ (c • β) = c • coordinateWedgeOne θ β := by
  rw [coordinateWedgeOne, coordinateWedgeOne, ← alternatizeUncurryFin_smul]
  congr 1
  ext u v
  simp [ContinuousLinearMap.smulRight_apply, smul_comm (θ u) c]

private theorem coordinateWedgeOne_coordinateWedgeOne {n : ℕ} (θ φ : E →L[ℝ] ℝ) (β : Form E n) :
    coordinateWedgeOne θ (coordinateWedgeOne φ β) =
      twiceAlternatize ((multiplyCovector β).comp (θ.smulRight φ)) := by
  unfold coordinateWedgeOne twiceAlternatize
  congr 1
  ext u v
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    map_smul, ← alternatizeUncurryFinCLM_apply]
  rfl

/-- Wedging twice with one covector annihilates every alternating form. -/
theorem coordinateWedgeOne_self {n : ℕ} (θ : E →L[ℝ] ℝ) (β : Form E n) :
    coordinateWedgeOne θ (coordinateWedgeOne θ β) = 0 := by
  rw [coordinateWedgeOne_coordinateWedgeOne]
  apply alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
  intro u v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, map_smul,
    _root_.smul_apply, multiplyCovector_apply]
  exact smul_comm (θ u) (θ v) β

/-- Wedging with a decomposable two-form is the composition of its two
one-form wedge operators. -/
theorem coordinateWedgeTwo_decomposable {n : ℕ} (θ φ : E →L[ℝ] ℝ) (β : Form E n) :
    coordinateWedgeTwo (coordinateWedgeOne θ (ofSubsingleton ℝ E ℝ 0 φ)) β =
      coordinateWedgeOne θ (coordinateWedgeOne φ β) := by
  change coordinateWedgeTwo (coordinateWedgeOne θ (oneFormIso φ)) β = _
  let ζ : E →L[ℝ] E →L[ℝ] ℝ := θ.smulRight φ
  let L := (oneFormIso (E := E)).toContinuousLinearEquiv.toContinuousLinearMap
  have h := L.hasFDerivAt.comp (0 : E) ζ.hasFDerivAt
  have hη : extDeriv (fun y => oneFormIso (ζ y)) 0 = coordinateWedgeOne θ (oneFormIso φ) := by
    change HasFDerivAt (fun y => oneFormIso (ζ y)) _ 0 at h
    rw [extDeriv, h.fderiv, coordinateWedgeOne]
    rfl
  rw [← hη]
  change coordinateWedgeTwo (extDeriv (fun y => ofSubsingleton ℝ E ℝ 0 (ζ y)) 0) β = _
  rw [coordinateWedgeTwo_extDeriv_oneForm _ _ _ ζ.differentiableAt,
    coordinateWedgeOne_coordinateWedgeOne, ζ.hasFDerivAt.fderiv]

/-- Wedging a two-form with a fixed alternating form is linear. -/
def coordinateWedgeTwoLinearLeft {n : ℕ} (β : Form E n) : Form E 2 →ₗ[ℝ] Form E (n + 2) where
  toFun η := coordinateWedgeTwo η β
  map_add' η ξ := by
    have h : curryTwoForm (η + ξ) = curryTwoForm η + curryTwoForm ξ := by
      ext u v
      simp only [curryTwoForm_apply, _root_.add_apply, ContinuousAlternatingMap.add_apply]
    simp only [coordinateWedgeTwo, h, ContinuousLinearMap.comp_add, twiceAlternatize_add, smul_add]
  map_smul' r η := by
    have h : curryTwoForm (r • η) = r • curryTwoForm η := by
      ext u v
      simp only [curryTwoForm_apply, _root_.smul_apply, ContinuousAlternatingMap.smul_apply]
    simp only [RingHom.id_apply, coordinateWedgeTwo, h, ContinuousLinearMap.comp_smul,
      twiceAlternatize, ← alternatizeUncurryFinCLM_apply, map_smul, smul_comm (2 : ℝ)⁻¹ r]

/-- Wedging a fixed two-form with an alternating form is linear. -/
def coordinateWedgeTwoLinearRight {n : ℕ} (η : Form E 2) : Form E n →ₗ[ℝ] Form E (n + 2) where
  toFun β := coordinateWedgeTwo η β
  map_add' β γ := by
    have h : multiplyCovector (β + γ) = multiplyCovector β + multiplyCovector γ := by
      ext θ u
      simp only [multiplyCovector_apply, _root_.add_apply, smul_add]
    simp only [coordinateWedgeTwo, h, ContinuousLinearMap.add_comp, twiceAlternatize_add, smul_add]
  map_smul' r β := by
    have h : multiplyCovector (r • β) = r • multiplyCovector β := by
      ext θ u
      simp only [multiplyCovector_apply, _root_.smul_apply, smul_comm (θ u) r β]
    simp only [RingHom.id_apply, coordinateWedgeTwo, h, ContinuousLinearMap.smul_comp,
      twiceAlternatize, ← alternatizeUncurryFinCLM_apply, ContinuousLinearMap.comp_smul,
      map_smul, smul_comm (2 : ℝ)⁻¹ r]

/-- Evaluating a wedge on a constant frame gives a finite sum over
the two slots of its first factor. -/
theorem coordinateWedgeTwo_apply_eq_sum {n : ℕ} (η : Form E 2) (β : Form E n)
    (v : Fin (n + 2) → E) :
    coordinateWedgeTwo η β v = (2 : ℝ)⁻¹ *
      ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ici i, (-1 : ℤ) ^ (i.val + j.val) •
        (η ![v i.castSucc, v j.succ] * β (j.removeNth (i.castSucc.removeNth v)) -
          η ![v j.succ, v i.castSucc] * β (j.removeNth (i.castSucc.removeNth v))) := by
  simp only [coordinateWedgeTwo, ContinuousAlternatingMap.smul_apply, twiceAlternatize,
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply, ContinuousLinearMap.comp_apply,
    multiplyCovector_apply, curryTwoForm_apply, smul_eq_mul]


/-- If the two-form comes from the normal directions, its wedge with
a tangential test form evaluates as a product on the split frame. -/
theorem coordinateWedgeTwo_apply_normal_tangent {n : ℕ} (P : E →L[ℝ] F)
    (η : Form F 2) (β : Form E n) (u w : E) (v : Fin n → E) (hv : ∀ j, P (v j) = 0) :
    coordinateWedgeTwo (η.compContinuousLinearMap P) β (Fin.cons u (Fin.cons w v)) =
      η ![P u, P w] * β v := by
  let V : Fin (n + 2) → E := Fin.cons u (Fin.cons w v)
  let N := η.compContinuousLinearMap P
  let term (i j : Fin (n + 1)) : ℝ := (-1 : ℤ) ^ (i.val + j.val) •
    (N ![V i.castSucc, V j.succ] * β (j.removeNth (i.castSucc.removeNth V)) -
      N ![V j.succ, V i.castSucc] * β (j.removeNth (i.castSucc.removeNth V)))
  rw [coordinateWedgeTwo_apply_eq_sum]
  change (2 : ℝ)⁻¹ * (∑ i : Fin (n + 1), ∑ j ∈ Finset.Ici i, term i j) = _
  have hTerm (i j : Fin (n + 1)) (hj : j ≠ 0) : term i j = 0 := by
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    have hZ : P (V k.succ.succ) = 0 := hv k
    have hA : N ![V i.castSucc, V k.succ.succ] = 0 := by
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      apply η.map_coord_zero (1 : Fin 2)
      exact hZ
    have hB : N ![V k.succ.succ, V i.castSucc] = 0 := by
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      apply η.map_coord_zero (0 : Fin 2)
      exact hZ
    unfold term
    simp only [hA, hB, zero_mul, sub_self, smul_zero]
  have hOuter : (∑ i : Fin (n + 1), ∑ j ∈ Finset.Ici i, term i j) = ∑ j ∈ Finset.Ici (0 : Fin (n + 1)), term 0 j := by
    apply Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)
    intro i _ hi
    apply Finset.sum_eq_zero
    intro j hj
    apply hTerm i j
    intro h
    exact hi (le_antisymm (h ▸ Finset.mem_Ici.mp hj) (Fin.zero_le _))
  rw [hOuter, Finset.sum_eq_single_of_mem 0 (Finset.mem_Ici.mpr le_rfl) (fun j _ hj => hTerm 0 j hj)]
  have hDrop : (0 : Fin (n + 1)).removeNth ((0 : Fin (n + 1)).castSucc.removeNth V) = v := by
    funext j
    simp [V]
  have hSwap : (![P u, P w] : Fin 2 → F) ∘ Equiv.swap (0 : Fin 2) 1 = ![P w, P u] := by
    funext j
    fin_cases j <;> rfl
  have hNeg := η.toAlternatingMap.map_swap (![P u, P w]) (i := 0) (j := 1) (by decide)
  rw [hSwap] at hNeg
  change η ![P w, P u] = -η ![P u, P w] at hNeg
  have hNormal : N ![V (0 : Fin (n + 1)).castSucc, V (0 : Fin (n + 1)).succ] = η ![P u, P w] := by
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  have hNormalFlip : N ![V (0 : Fin (n + 1)).succ, V (0 : Fin (n + 1)).castSucc] = η ![P w, P u] := by
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  unfold term
  rw [hDrop, hNormal, hNormalFlip, hNeg]
  simp only [Fin.val_zero, add_zero, pow_zero, one_zsmul]
  ring

/-- Evaluating the wedge of continuous coordinate forms on fixed
vectors gives a continuous coefficient. -/
theorem coordinateWedgeTwo_apply_continuousOn {X : Type*} [TopologicalSpace X]
    {n : ℕ} {U : Set X} {η : X → Form E 2} {β : X → Form E n}
    (hη : ContinuousOn η U) (hβ : ContinuousOn β U) (v : Fin (n + 2) → E) :
    ContinuousOn (fun x => coordinateWedgeTwo (η x) (β x) v) U := by
  simp only [coordinateWedgeTwo_apply_eq_sum]
  apply continuousOn_const.mul
  let h (i j : Fin (n + 1)) (x : X) := (-1 : ℤ) ^ (i.val + j.val) •
    (η x ![v i.castSucc, v j.succ] * β x (j.removeNth (i.castSucc.removeNth v)) -
      η x ![v j.succ, v i.castSucc] * β x (j.removeNth (i.castSucc.removeNth v)))
  change ContinuousOn (fun x => ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ici i, h i j x) U
  refine continuousOn_finsetSum Finset.univ fun i _ => ?_
  refine continuousOn_finsetSum (Finset.Ici i) fun j _ => ?_
  have hEval (a : Fin 2 → E) := (ContinuousAlternatingMap.apply ℝ E ℝ a).continuous.comp_continuousOn hη
  have hVal := (ContinuousAlternatingMap.apply ℝ E ℝ (j.removeNth (i.castSucc.removeNth v))).continuous.comp_continuousOn hβ
  exact (((hEval ![v i.castSucc, v j.succ]).mul hVal).sub
    ((hEval ![v j.succ, v i.castSucc]).mul hVal)).const_smul ((-1 : ℤ) ^ (i.val + j.val))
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
