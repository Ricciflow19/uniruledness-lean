import Uniruledness.AbelianCover.ToricRayZeroProjectiveMetric
import Uniruledness.AbelianCover.ClosedCoordinateTwoFormPowers
import Uniruledness.AbelianCover.CoordinateWedgeSquareDifference
import Uniruledness.AbelianCover.ComplexPositiveFormPullback

/-!
# Coordinate curvature of the projective metric on the exceptional surface
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap
open scoped BigOperators ContDiff

noncomputable section

private abbrev X := Fin 2 → ℂ
private abbrev N := toricRayZeroProjectiveNormSq

private def reCoordinate (k : Fin 2) : X →L[ℝ] ℝ :=
  Complex.reCLM.comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) k).restrictScalars ℝ)

private def imCoordinate (k : Fin 2) : X →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) k).restrictScalars ℝ)

private abbrev rePart (x v : X) : ℝ :=
  (x 0).re * (v 0).re + (x 0).im * (v 0).im + (x 1).re * (v 1).re + (x 1).im * (v 1).im

private abbrev imPart (x v : X) : ℝ :=
  (x 0).re * (v 0).im - (x 0).im * (v 0).re + (x 1).re * (v 1).im - (x 1).im * (v 1).re

private def reLinear (x : X) : X →L[ℝ] ℝ :=
  (x 0).re • reCoordinate 0 + (x 0).im • imCoordinate 0 +
    (x 1).re • reCoordinate 1 + (x 1).im • imCoordinate 1

private def imLinear (v : X) : X →L[ℝ] ℝ :=
  (v 0).im • reCoordinate 0 - (v 0).re • imCoordinate 0 +
    (v 1).im • reCoordinate 1 - (v 1).re • imCoordinate 1

private theorem reLinear_apply (x v : X) : reLinear x v = rePart x v := rfl

private theorem imLinear_apply (v x : X) : imLinear v x = imPart x v := by
  change (v 0).im * (x 0).re - (v 0).re * (x 0).im + (v 1).im * (x 1).re - (v 1).re * (x 1).im = _
  ring

private theorem normSq_hasFDerivAt (x : X) : HasFDerivAt N ((2 : ℝ) • reLinear x) x := by
  let f (k : Fin 2) := (reCoordinate k).hasFDerivAt (x := x)
  let g (k : Fin 2) := (imCoordinate k).hasFDerivAt (x := x)
  have h := (((hasFDerivAt_const (c := (1 : ℝ)) x).add (((f 0).mul (f 0)).add ((g 0).mul (g 0)))).add
    (((f 1).mul (f 1)).add ((g 1).mul (g 1))))
  convert h using 1
  · funext y
    rfl
  · apply ContinuousLinearMap.ext
    intro v
    change (2 : ℝ) * rePart x v = 0 + ((x 0).re * (v 0).re + (x 0).re * (v 0).re +
      ((x 0).im * (v 0).im + (x 0).im * (v 0).im)) +
      ((x 1).re * (v 1).re + (x 1).re * (v 1).re + ((x 1).im * (v 1).im + (x 1).im * (v 1).im))
    ring

private theorem potentialOneForm_apply (x : X) (v : Fin 1 → X) :
    complexPotentialOneForm (fun y => Real.log ((N y)⁻¹)) x v = -2 * imPart x (v 0) / N x := by
  let Jv : X := Complex.I • v 0
  have hLog := ((normSq_hasFDerivAt x).log (toricRayZeroProjectiveNormSq_pos x).ne').neg
  have hLog' : HasFDerivAt (fun y => Real.log ((N y)⁻¹)) (-((N x)⁻¹ • ((2 : ℝ) • reLinear x))) x := by
    rw [show (fun y : X => Real.log ((N y)⁻¹)) = -(fun y : X => Real.log (N y)) from
      funext fun _ => Real.log_inv _]
    exact hLog
  change -(fderiv ℝ (fun y => Real.log ((N y)⁻¹)) x Jv) = _
  rw [hLog'.fderiv]
  simp only [_root_.neg_apply, neg_neg, _root_.smul_apply, smul_eq_mul, reLinear_apply]
  have hJr (i : Fin 2) : (Jv i).re = -((v 0) i).im := Complex.I_mul_re _
  have hJi (i : Fin 2) : (Jv i).im = ((v 0) i).re := Complex.I_mul_im _
  simp only [rePart, imPart, hJr, hJi, div_eq_mul_inv]
  ring

private theorem potentialOneForm_fderiv (x : X) (v : Fin 1 → X) (u : X) :
    fderiv ℝ (fun y => complexPotentialOneForm (fun w => Real.log ((N w)⁻¹)) y v) x u =
      -2 * imPart u (v 0) / N x + 4 * imPart x (v 0) * rePart x u / (N x) ^ 2 := by
  have hFun : (fun y => complexPotentialOneForm (fun w => Real.log ((N w)⁻¹)) y v) =
      fun y => (-2 : ℝ) * imLinear (v 0) y / N y := by
    funext y
    rw [potentialOneForm_apply, imLinear_apply]
  have hInv := (hasDerivAt_inv (toricRayZeroProjectiveNormSq_pos x).ne').comp_hasFDerivAt x (normSq_hasFDerivAt x)
  have hDeriv := (((imLinear (v 0)).hasFDerivAt (x := x)).const_mul (-2 : ℝ)).mul hInv
  have hD := hDeriv.fderiv
  change fderiv ℝ (fun y => -2 * imLinear (v 0) y * (N y)⁻¹) x = _ at hD
  simp only [div_eq_mul_inv] at hFun
  rw [hFun, hD]
  simp only [Function.comp_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, imLinear_apply,
    reLinear_apply]
  field_simp [(toricRayZeroProjectiveNormSq_pos x).ne']
  ring

set_option maxHeartbeats 3500000 in
/-- The real curvature in terms of the real and imaginary Hermitian pairings of tangent vectors. -/
theorem toricRayZeroProjectiveCurvature_apply (x u v : X) :
    hermitianLineCurvature (fun y => (N y)⁻¹) x ![u, v] =
      -4 * imPart u v / N x +
        4 * (rePart x u * imPart x v - rePart x v * imPart x u) / (N x) ^ 2 := by
  have hLog : ContDiff ℝ ∞ (fun y => Real.log ((N y)⁻¹)) := by
    simpa only [Real.log_inv] using
      (toricRayZeroProjectiveNormSq_smooth.log (fun z => (toricRayZeroProjectiveNormSq_pos z).ne')).neg
  let L := (ofSubsingletonLIE (𝕜 := ℝ) (E := X) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv
  have hCov := complexPotentialCovector_contDiffOn_of_succ (r := 1) isOpen_univ
    (hLog.contDiffOn.of_le (by simp))
  have hOne : ContDiffOn ℝ 1 (complexPotentialOneForm (fun y => Real.log ((N y)⁻¹))) Set.univ :=
    L.contDiff.comp_contDiffOn hCov
  have hf : DifferentiableAt ℝ (complexPotentialOneForm (fun y => Real.log ((N y)⁻¹))) x :=
    (hOne.contDiffAt (by simp)).differentiableAt one_ne_zero
  rw [hermitianLineCurvature, extDeriv_apply hf, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, ← sub_eq_add_neg,
    potentialOneForm_fderiv]
  have h₀ : ((0 : Fin 2).removeNth ![u, v]) 0 = v := rfl
  have h₁ : ((1 : Fin 2).removeNth ![u, v]) 0 = u := rfl
  rw [h₀, h₁]
  change (-2 * imPart u v / N x + 4 * imPart x v * rePart x u / (N x) ^ 2) -
    (-2 * imPart v u / N x + 4 * imPart x u * rePart x v / (N x) ^ 2) = _
  ring


set_option maxHeartbeats 2600000 in
/-- The real projective curvature is strictly negative on each complex line. -/
theorem toricRayZeroProjectiveCurvature_apply_complexLine_neg (x u : X) (hu : u ≠ 0) :
    hermitianLineCurvature (fun y => (N y)⁻¹) x ![u, Complex.I • u] < 0 := by
  rw [toricRayZeroProjectiveCurvature_apply]
  let U := Complex.normSq (u 0) + Complex.normSq (u 1)
  let S := Complex.normSq (x 0 * u 1 - x 1 * u 0)
  have hU : 0 < U := by
    have h : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra! h
      apply hu
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h)
  have hR (j : Fin 2) : ((Complex.I • u) j).re = -(u j).im := Complex.I_mul_re _
  have hI (j : Fin 2) : ((Complex.I • u) j).im = (u j).re := Complex.I_mul_im _
  have hLine : imPart u (Complex.I • u) = U := by
    dsimp only [imPart]
    simp only [U, hR, hI, Complex.normSq_apply]
    ring
  have hLagrange :
      rePart x u * imPart x (Complex.I • u) - rePart x (Complex.I • u) * imPart x u =
        (N x - 1) * U - S := by
    dsimp only [rePart, imPart]
    simp only [N, toricRayZeroProjectiveNormSq, U, S, hR, hI, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im]
    ring
  rw [hLine, hLagrange]
  have hN := toricRayZeroProjectiveNormSq_pos x
  have hEq : -4 * U / N x + 4 * ((N x - 1) * U - S) / (N x) ^ 2 =
      -4 * (U + S) / (N x) ^ 2 := by
    field_simp [hN.ne']
    ring
  rw [hEq]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) (add_pos_of_pos_of_nonneg hU (Complex.normSq_nonneg _)))
    (pow_pos hN _)

private theorem twoForm_apply_flip (η : X [⋀^Fin 2]→L[ℝ] ℝ) (u v : X) :
    η ![v, u] = -η ![u, v] := by
  have h := η.toAlternatingMap.map_swap (![u, v]) (i := 0) (j := 1) Fin.zero_ne_one
  have hSwap : (![u, v] : Fin 2 → X) ∘ Equiv.swap 0 1 = ![v, u] := by
    funext i
    fin_cases i <;> simp
  change η ((![u, v] : Fin 2 → X) ∘ Equiv.swap 0 1) = -η ![u, v] at h
  rwa [hSwap] at h

private theorem twoFormPower_one (η : X [⋀^Fin 2]→L[ℝ] ℝ) : coordinateTwoFormPower η 1 = η := by
  ext v
  rw [coordinateTwoFormPower, coordinateWedgeTwo_apply_eq_sum]
  have hI : Finset.Ici (0 : Fin 1) = Finset.univ := by decide
  rw [Fin.sum_univ_one, hI, Fin.sum_univ_one]
  norm_num only [Fin.val_zero, Nat.zero_add, pow_zero, one_zsmul]
  change (1 / 2 : ℝ) * (η ![v 0, v 1] * 1 - η ![v 1, v 0] * 1) = η v
  have hV : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
  rw [twoForm_apply_flip η (v 0) (v 1), hV]
  ring

set_option maxHeartbeats 3500000 in
private theorem twoFormSquare_evaluation (η : X [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → X) :
    coordinateTwoFormPower η 2 v = 2 *
      (η ![v 0, v 1] * η ![v 2, v 3] - η ![v 0, v 2] * η ![v 1, v 3] + η ![v 0, v 3] * η ![v 1, v 2]) := by
  rw [coordinateTwoFormPower, twoFormPower_one, coordinateWedgeTwo_apply_eq_sum]
  have h₀ : Finset.Ici (0 : Fin 3) = Finset.univ := by decide
  have h₁ : Finset.Ici (1 : Fin 3) = {1, 2} := by decide
  have h₂ : Finset.Ici (2 : Fin 3) = {2} := by decide
  rw [Fin.sum_univ_three, h₀, h₁, h₂, Fin.sum_univ_three, Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_singleton]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_add, pow_zero, pow_one, Nat.reduceAdd,
    Int.reducePow, one_zsmul, neg_one_zsmul, ← sub_eq_add_neg]
  have hTerms (i j k l : Fin 4) :
      η ![v i, v j] * η ![v k, v l] - η ![v j, v i] * η ![v k, v l] =
        2 * η ![v i, v j] * η ![v k, v l] := by
    rw [twoForm_apply_flip]
    ring
  have h01 : (0 : Fin 3).removeNth ((0 : Fin 3).castSucc.removeNth v) = ![v 2, v 3] := by
    funext i
    fin_cases i <;> rfl
  have h02 : (1 : Fin 3).removeNth ((0 : Fin 3).castSucc.removeNth v) = ![v 1, v 3] := by
    funext i
    fin_cases i <;> rfl
  have h03 : (2 : Fin 3).removeNth ((0 : Fin 3).castSucc.removeNth v) = ![v 1, v 2] := by
    funext i
    fin_cases i <;> rfl
  have h12 : (1 : Fin 3).removeNth ((1 : Fin 3).castSucc.removeNth v) = ![v 0, v 3] := by
    funext i
    fin_cases i <;> rfl
  have h13 : (2 : Fin 3).removeNth ((1 : Fin 3).castSucc.removeNth v) = ![v 0, v 2] := by
    funext i
    fin_cases i <;> rfl
  have h23 : (2 : Fin 3).removeNth ((2 : Fin 3).castSucc.removeNth v) = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  simp only [h01, h02, h03, h12, h13, h23]
  change (1 / 2 : ℝ) *
    (( (η ![v 0, v 1] * η ![v 2, v 3] - η ![v 1, v 0] * η ![v 2, v 3]) -
        (η ![v 0, v 2] * η ![v 1, v 3] - η ![v 2, v 0] * η ![v 1, v 3]) +
        (η ![v 0, v 3] * η ![v 1, v 2] - η ![v 3, v 0] * η ![v 1, v 2])) +
      ((η ![v 1, v 2] * η ![v 0, v 3] - η ![v 2, v 1] * η ![v 0, v 3]) -
        (η ![v 1, v 3] * η ![v 0, v 2] - η ![v 3, v 1] * η ![v 0, v 2])) +
      (η ![v 2, v 3] * η ![v 0, v 1] - η ![v 3, v 2] * η ![v 0, v 1])) = _
  simp only [hTerms]
  ring

/-- Real coordinates ordered by the real and imaginary direction of
the first complex coordinate, then of the second. -/
def toricProjectiveRealBasis : Module.Basis (Fin 4) ℝ X :=
  ((Complex.basisOneI.prod Complex.basisOneI).map (LinearEquiv.piFinTwo ℝ (fun _ : Fin 2 => ℂ)).symm).reindex
    finSumFinEquiv

private theorem toricProjectiveRealBasis_coe :
    (toricProjectiveRealBasis : Fin 4 → X) = ![![1, 0], ![Complex.I, 0], ![0, 1], ![0, Complex.I]] := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  have h₀ : e.symm 0 = Sum.inl 0 := by decide
  have h₁ : e.symm 1 = Sum.inl 1 := by decide
  have h₂ : e.symm 2 = Sum.inr 0 := by decide
  have h₃ : e.symm 3 = Sum.inr 1 := by decide
  let A := LinearEquiv.piFinTwo ℝ (fun _ : Fin 2 => ℂ)
  have hA (i : Fin 4) : A (toricProjectiveRealBasis i) = (Complex.basisOneI.prod Complex.basisOneI) (e.symm i) := by
    simp [toricProjectiveRealBasis, e, A]
  funext i
  apply A.injective
  rw [hA]
  fin_cases i
  · change (Complex.basisOneI.prod Complex.basisOneI) (e.symm 0) = (1, 0)
    rw [h₀]
    ext <;> simp [Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd, Complex.coe_basisOneI]
  · change (Complex.basisOneI.prod Complex.basisOneI) (e.symm 1) = (Complex.I, 0)
    rw [h₁]
    ext <;> simp [Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd, Complex.coe_basisOneI]
  · change (Complex.basisOneI.prod Complex.basisOneI) (e.symm 2) = (0, 1)
    rw [h₂]
    ext <;> simp [Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd, Complex.coe_basisOneI]
  · change (Complex.basisOneI.prod Complex.basisOneI) (e.symm 3) = (0, Complex.I)
    rw [h₃]
    ext <;> simp [Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd, Complex.coe_basisOneI]

set_option maxHeartbeats 6000000 in
/-- The square of the projective curvature has the usual reciprocal cubic density. -/
theorem toricRayZeroProjectiveCurvature_square (x : X) :
    coordinateTwoFormPower (hermitianLineCurvature (fun y => (N y)⁻¹) x) 2 toricProjectiveRealBasis =
      32 / (N x) ^ 3 := by
  rw [toricProjectiveRealBasis_coe]
  let e : Fin 4 → X := ![![1, 0], ![Complex.I, 0], ![0, 1], ![0, Complex.I]]
  change coordinateTwoFormPower (hermitianLineCurvature (fun y => (N y)⁻¹) x) 2 e = _
  rw [twoFormSquare_evaluation]
  have h₀ : e 0 = ![1, 0] := rfl
  have h₁ : e 1 = ![Complex.I, 0] := rfl
  have h₂ : e 2 = ![0, 1] := rfl
  have h₃ : e 3 = ![0, Complex.I] := rfl
  simp only [h₀, h₁, h₂, h₃, Matrix.cons_val_zero, Matrix.cons_val_one,
    toricRayZeroProjectiveCurvature_apply, rePart, imPart, Complex.one_re, Complex.one_im,
    Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, mul_one,
    add_zero, zero_add, sub_zero, zero_sub]
  field_simp [(toricRayZeroProjectiveNormSq_pos x).ne']
  simp only [toricRayZeroProjectiveNormSq, Complex.normSq_apply]
  ring

private def pairedTwoForm (η : X [⋀^Fin 2]→L[ℝ] ℝ) : X →L[ℝ] X →L[ℝ] ℝ :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := X) (F := ℝ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    η.curryLeft

private theorem pairedTwoForm_apply (η : X [⋀^Fin 2]→L[ℝ] ℝ) (u v : X) :
    pairedTwoForm η u v = η ![u, v] := by
  change η.curryLeft u (fun _ : Fin 1 => v) = _
  rw [curryLeft_apply_apply]
  congr
  funext i
  fin_cases i
  rfl

private theorem wedgeTwoForms_evaluation (η θ : X [⋀^Fin 2]→L[ℝ] ℝ) :
    let e := toricProjectiveRealBasis
    coordinateWedgeTwo η (coordinateTwoFormPower θ 1) e =
      η ![e 0, e 1] * θ ![e 2, e 3] + θ ![e 0, e 1] * η ![e 2, e 3] -
      η ![e 0, e 2] * θ ![e 1, e 3] - θ ![e 0, e 2] * η ![e 1, e 3] +
      η ![e 0, e 3] * θ ![e 1, e 2] + θ ![e 0, e 3] * η ![e 1, e 2] := by
  let e := toricProjectiveRealBasis
  have hs := coordinateWedgeTwo_swap e η θ (coordinateTwoFormPower (0 : X [⋀^Fin 2]→L[ℝ] ℝ) 0)
  change coordinateWedgeTwo η (coordinateTwoFormPower θ 1) =
    coordinateWedgeTwo θ (coordinateTwoFormPower η 1) at hs
  have hSwap := DFunLike.congr_fun hs (e : Fin 4 → X)
  have ha :
      coordinateTwoFormPower (η + θ) 2 e = coordinateTwoFormPower η 2 e +
        coordinateTwoFormPower θ 2 e + 2 * coordinateWedgeTwo η (coordinateTwoFormPower θ 1) e := by
    change coordinateWedgeTwo (η + θ) (coordinateTwoFormPower (η + θ) 1) e =
      coordinateWedgeTwo η (coordinateTwoFormPower η 1) e +
        coordinateWedgeTwo θ (coordinateTwoFormPower θ 1) e +
          2 * coordinateWedgeTwo η (coordinateTwoFormPower θ 1) e
    simp only [twoFormPower_one]
    change coordinateWedgeTwoLinearRight (η + θ) (η + θ) e =
      coordinateWedgeTwoLinearRight η η e + coordinateWedgeTwoLinearRight θ θ e +
        2 * coordinateWedgeTwoLinearRight η θ e
    rw [map_add]
    change coordinateWedgeTwoLinearLeft η (η + θ) e + coordinateWedgeTwoLinearLeft θ (η + θ) e = _
    rw [map_add, map_add]
    simp only [ContinuousAlternatingMap.add_apply]
    change coordinateWedgeTwo η η e + coordinateWedgeTwo θ η e +
      (coordinateWedgeTwo η θ e + coordinateWedgeTwo θ θ e) =
      coordinateWedgeTwo η η e + coordinateWedgeTwo θ θ e + 2 * coordinateWedgeTwo η θ e
    simp only [twoFormPower_one] at hSwap
    rw [← hSwap]
    ring
  change coordinateWedgeTwo η (coordinateTwoFormPower θ 1) e = _
  simp only [twoFormSquare_evaluation, ContinuousAlternatingMap.add_apply] at ha
  linarith only [ha]

set_option maxHeartbeats 10000000 in
/-- The projective curvature has strictly negative mixed density against any positive real (1,1) form. -/
theorem toricRayZeroProjectiveCurvature_wedge_neg (x : X) (η : X [⋀^Fin 2]→L[ℝ] ℝ)
    (hJ : ∀ v w, η ![Complex.I • v, Complex.I • w] = η ![v, w])
    (hPos : PositiveOnComplexLines η) :
    coordinateWedgeTwo η (coordinateTwoFormPower (hermitianLineCurvature (fun y => (N y)⁻¹) x) 1)
      toricProjectiveRealBasis < 0 := by
  let e : Fin 4 → X := ![![1, 0], ![Complex.I, 0], ![0, 1], ![0, Complex.I]]
  let B := pairedTwoForm η
  have h01 : Complex.I • e 0 = e 1 := by ext j; fin_cases j <;> simp [e]
  have h23 : Complex.I • e 2 = e 3 := by ext j; fin_cases j <;> simp [e]
  have h32 : Complex.I • e 3 = -e 2 := by ext j; fin_cases j <;> simp [e, Complex.I_mul_I]
  have h13 : B (e 1) (e 3) = B (e 0) (e 2) := by
    simpa only [B, pairedTwoForm_apply, h01, h23] using hJ (e 0) (e 2)
  have h12 : B (e 1) (e 2) = -B (e 0) (e 3) := by
    have h := hJ (e 0) (e 3)
    rw [h01, h32, ← pairedTwoForm_apply, ← pairedTwoForm_apply] at h
    simpa only [map_neg, neg_eq_iff_eq_neg] using h
  have hRep (v : X) : v = (v 0).re • e 0 + (v 0).im • e 1 + (v 1).re • e 2 + (v 1).im • e 3 := by
    ext j
    fin_cases j <;> simp [e, Complex.real_smul, Complex.re_add_im]
  have hSkew (u v : X) : B v u = -B u v := by
    simp only [B, pairedTwoForm_apply, twoForm_apply_flip η u v]
  have hDiag (u : X) : B u u = 0 := by
    change pairedTwoForm η u u = _
    rw [pairedTwoForm_apply]
    exact η.map_eq_zero_of_eq _ (show (![u,u] : Fin 2 → X) 0 = ![u,u] 1 by rfl) Fin.zero_ne_one
  have hxVal :
      η ![x, Complex.I • x] =
        ((x 0).re ^ 2 + (x 0).im ^ 2) * B (e 0) (e 1) +
        ((x 1).re ^ 2 + (x 1).im ^ 2) * B (e 2) (e 3) +
        2 * ((x 0).im * (x 1).re - (x 0).re * (x 1).im) * B (e 0) (e 2) +
        2 * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) * B (e 0) (e 3) := by
    rw [← pairedTwoForm_apply]
    change B x (Complex.I • x) = _
    conv_lhs => arg 1; rw [hRep x]
    conv_lhs => arg 2; rw [hRep (Complex.I • x)]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, zero_add, hDiag, hSkew (e 0) (e 1), hSkew (e 0) (e 2), hSkew (e 0) (e 3),
      hSkew (e 1) (e 2), hSkew (e 1) (e 3), hSkew (e 2) (e 3), h12, h13]
    ring
  have hPair : coordinateWedgeTwo η (coordinateTwoFormPower (hermitianLineCurvature (fun y => (N y)⁻¹) x) 1)
      toricProjectiveRealBasis =
      -4 * (B (e 0) (e 1) + B (e 2) (e 3) + η ![x, Complex.I • x]) / (N x) ^ 2 := by
    rw [wedgeTwoForms_evaluation, toricProjectiveRealBasis_coe, hxVal]
    let Ω := hermitianLineCurvature (fun y => (N y)⁻¹) x
    change η ![e 0, e 1] * Ω ![e 2, e 3] + Ω ![e 0, e 1] * η ![e 2, e 3] -
      η ![e 0, e 2] * Ω ![e 1, e 3] - Ω ![e 0, e 2] * η ![e 1, e 3] +
      η ![e 0, e 3] * Ω ![e 1, e 2] + Ω ![e 0, e 3] * η ![e 1, e 2] = _
    simp only [← pairedTwoForm_apply η]
    change B (e 0) (e 1) * Ω ![e 2, e 3] + Ω ![e 0, e 1] * B (e 2) (e 3) -
      B (e 0) (e 2) * Ω ![e 1, e 3] - Ω ![e 0, e 2] * B (e 1) (e 3) +
      B (e 0) (e 3) * Ω ![e 1, e 2] + Ω ![e 0, e 3] * B (e 1) (e 2) = _
    rw [h13, h12]
    have h₀ : e 0 = ![1, 0] := rfl
    have h₁ : e 1 = ![Complex.I, 0] := rfl
    have h₂ : e 2 = ![0, 1] := rfl
    have h₃ : e 3 = ![0, Complex.I] := rfl
    simp only [Ω, h₀, h₁, h₂, h₃, Matrix.cons_val_zero, Matrix.cons_val_one,
      toricRayZeroProjectiveCurvature_apply, rePart, imPart, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, add_zero, zero_add, sub_zero, zero_sub]
    field_simp [(toricRayZeroProjectiveNormSq_pos x).ne']
    simp only [toricRayZeroProjectiveNormSq, Complex.normSq_apply]
    ring
  have hE0 : e 0 ≠ 0 := by intro h; have h' := congrFun h 0; simp [e] at h'
  have hE2 : e 2 ≠ 0 := by intro h; have h' := congrFun h 1; simp [e] at h'
  have hA : 0 < B (e 0) (e 1) := by rw [pairedTwoForm_apply, ← h01]; exact hPos _ hE0
  have hB : 0 < B (e 2) (e 3) := by rw [pairedTwoForm_apply, ← h23]; exact hPos _ hE2
  have hX : 0 ≤ η ![x, Complex.I • x] := by
    by_cases h : x = 0
    · simpa only [h, smul_zero, ← pairedTwoForm_apply η] using (hDiag 0).ge
    · exact (hPos x h).le
  rw [hPair]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (by linarith))
    (sq_pos_of_pos (toricRayZeroProjectiveNormSq_pos x))

end

end Uniruledness.AbelianCover
