import Uniruledness.AbelianCover.BranchScrollDiagonalCubic

/-!
# Cramer's rule over the coordinate rings of the generic cubic charts
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {R : Type*} [CommRing R]

/-- Recover the three linear coordinates using the inverse of the
determinant of the first three branch forms. -/
def branchScrollRecoverWithUnit (a : Fin 4 → R × R) (v : Fin 4 → R) (D : Rˣ) : R × R × R :=
  let x := (↑(D⁻¹) : R) * ((v 1 - v 0) * ((a 2).2 - (a 0).2) - (v 2 - v 0) * ((a 1).2 - (a 0).2))
  let y := (↑(D⁻¹) : R) * (((a 1).1 - (a 0).1) * (v 2 - v 0) - ((a 2).1 - (a 0).1) * (v 1 - v 0))
  (v 0 - x * (a 0).1 - y * (a 0).2, x, y)

/-- Transport the two coefficients of each branch form along a ring map. -/
def branchScrollMapCoefficients {S : Type*} [CommRing S] (f : R →+* S) (a : Fin 4 → R × R) :
    Fin 4 → S × S :=
  fun i => (f (a i).1, f (a i).2)

theorem branchScrollMinor_map_coefficients {S : Type*} [CommRing S] (f : R →+* S)
    (a : Fin 4 → R × R) (i j k : Fin 4) :
    branchScrollMinor (branchScrollMapCoefficients f a) i j k = f (branchScrollMinor a i j k) := by
  simp [branchScrollMapCoefficients, branchScrollMinor]

theorem branchScrollDiagonalCoefficients_map {S : Type*} [CommRing S] (f : R →+* S)
    (a : Fin 4 → R × R) (i : Fin 4) :
    branchScrollDiagonalCoefficients (branchScrollMapCoefficients f a) i =
      f (branchScrollDiagonalCoefficients a i) := by
  fin_cases i <;> simp [branchScrollDiagonalCoefficients, branchScrollMinor_map_coefficients]

theorem branchScrollRecoverWithUnit_map {S : Type*} [CommRing S] (f : R →+* S)
    (a : Fin 4 → R × R) (v : Fin 4 → R) (D : Rˣ) :
    let p := branchScrollRecoverWithUnit a v D
    branchScrollRecoverWithUnit (branchScrollMapCoefficients f a) (f ∘ v) (Units.map f.toMonoidHom D) =
      (f p.1, f p.2.1, f p.2.2) := by
  have h : (↑((Units.map f.toMonoidHom D)⁻¹) : S) = f (↑(D⁻¹) : R) := rfl
  simp [branchScrollRecoverWithUnit, branchScrollMapCoefficients, h, Function.comp_apply]

private theorem branchScrollDet_mul_cancel (a : Fin 4 → R × R) (D : Rˣ)
    (hD : branchScrollMinor a 0 1 2 = ↑D) :
    Function.Injective (fun z : R => branchScrollMinor a 0 1 2 * z) := by
  intro x y h
  change branchScrollMinor a 0 1 2 * x = branchScrollMinor a 0 1 2 * y at h
  rw [hD] at h
  have h' := congrArg (fun t => (↑(D⁻¹) : R) * t) h
  have hOne : (↑(D⁻¹) : R) * ↑D = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  simpa only [← mul_assoc, hOne, one_mul] using h'

/-- A quadruple satisfying the linear relation comes from the
recovered triple when the chosen determinant is invertible. -/
theorem branchScrollValue_recoverWithUnit (a : Fin 4 → R × R) (v : Fin 4 → R)
    (D : Rˣ) (hD : branchScrollMinor a 0 1 2 = ↑D)
    (hv : ∑ i, branchScrollDiagonalCoefficients a i * v i = 0) :
    let p := branchScrollRecoverWithUnit a v D
    branchScrollValue a p.1 p.2.1 p.2.2 = v := by
  let d := branchScrollMinor a 0 1 2
  let x := (branchScrollRecoverWithUnit a v D).2.1
  let y := (branchScrollRecoverWithUnit a v D).2.2
  let u := (branchScrollRecoverWithUnit a v D).1
  have hOne : d * (↑(D⁻¹) : R) = 1 := by
    change branchScrollMinor a 0 1 2 * (↑(D⁻¹) : R) = 1
    rw [hD, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hx : d * x =
      (v 1 - v 0) * ((a 2).2 - (a 0).2) - (v 2 - v 0) * ((a 1).2 - (a 0).2) := by
    change d * ((↑(D⁻¹) : R) * _) = _
    rw [← mul_assoc, hOne, one_mul]
  have hy : d * y =
      ((a 1).1 - (a 0).1) * (v 2 - v 0) - ((a 2).1 - (a 0).1) * (v 1 - v 0) := by
    change d * ((↑(D⁻¹) : R) * _) = _
    rw [← mul_assoc, hOne, one_mul]
  have h₀ : branchScrollValue a u x y 0 = v 0 := by
    change v 0 - x * (a 0).1 - y * (a 0).2 + x * (a 0).1 + y * (a 0).2 = v 0
    ring
  have h₁ : branchScrollValue a u x y 1 = v 1 := by
    apply branchScrollDet_mul_cancel a D hD
    change d * (v 0 - x * (a 0).1 - y * (a 0).2 + x * (a 1).1 + y * (a 1).2) = d * v 1
    dsimp only [d, branchScrollMinor] at hx hy ⊢
    linear_combination ((a 1).1 - (a 0).1) * hx + ((a 1).2 - (a 0).2) * hy
  have h₂ : branchScrollValue a u x y 2 = v 2 := by
    apply branchScrollDet_mul_cancel a D hD
    change d * (v 0 - x * (a 0).1 - y * (a 0).2 + x * (a 2).1 + y * (a 2).2) = d * v 2
    dsimp only [d, branchScrollMinor] at hx hy ⊢
    linear_combination ((a 2).1 - (a 0).1) * hx + ((a 2).2 - (a 0).2) * hy
  have h₃ : branchScrollValue a u x y 3 = v 3 := by
    apply branchScrollDet_mul_cancel a D hD
    let b := branchScrollDiagonalCoefficients a
    have h := branchScrollValue_diagonalRelation a u x y
    simp only [Fin.sum_univ_four, h₀, h₁, h₂] at h hv
    change d * branchScrollValue a u x y 3 = d * v 3
    change b 0 * v 0 + b 1 * v 1 + b 2 * v 2 + d * branchScrollValue a u x y 3 = 0 at h
    change b 0 * v 0 + b 1 * v 1 + b 2 * v 2 + d * v 3 = 0 at hv
    linear_combination h - hv
  change branchScrollValue a u x y = v
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

/-- Recovery is a left inverse to evaluation at the four branch forms. -/
theorem branchScrollRecoverWithUnit_value (a : Fin 4 → R × R) (u x y : R)
    (D : Rˣ) (hD : branchScrollMinor a 0 1 2 = ↑D) :
    branchScrollRecoverWithUnit a (branchScrollValue a u x y) D = (u, x, y) := by
  let v := branchScrollValue a u x y
  let w := branchScrollRecoverWithUnit a v D
  have hInv : (↑(D⁻¹) : R) * branchScrollMinor a 0 1 2 = 1 := by
    rw [hD, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hx : w.2.1 = x := by
    have h : (v 1 - v 0) * ((a 2).2 - (a 0).2) - (v 2 - v 0) * ((a 1).2 - (a 0).2) =
        branchScrollMinor a 0 1 2 * x := by
      dsimp [v, branchScrollValue, branchScrollMinor]
      ring
    change (↑(D⁻¹) : R) * _ = x
    rw [h, ← mul_assoc, hInv, one_mul]
  have hy : w.2.2 = y := by
    have h : ((a 1).1 - (a 0).1) * (v 2 - v 0) - ((a 2).1 - (a 0).1) * (v 1 - v 0) =
        branchScrollMinor a 0 1 2 * y := by
      dsimp [v, branchScrollValue, branchScrollMinor]
      ring
    change (↑(D⁻¹) : R) * _ = y
    rw [h, ← mul_assoc, hInv, one_mul]
  have hu : w.1 = u := by
    change v 0 - w.2.1 * (a 0).1 - w.2.2 * (a 0).2 = u
    rw [hx, hy]
    dsimp [v, branchScrollValue]
    ring
  exact Prod.ext hu (Prod.ext hx hy)

/-- In the affine diagonal chart, a second invertible coordinate gives
the three normalized branch cube equations over the coordinate ring. -/
theorem branchScroll_radicals_of_diagonalCubic_overRing (a : Fin 4 → R × R) (r : Fin 3 → R)
    (D : Rˣ) (hD : branchScrollMinor a 0 1 2 = ↑D)
    (hC : ∑ i, branchScrollDiagonalCoefficients a i * (Fin.lastCases 1 r i) ^ 3 = 0)
    (X : Rˣ) (hX : (branchScrollRecoverWithUnit a (fun i => (Fin.lastCases 1 r i) ^ 3) D).2.1 = ↑X) :
    let v : Fin 4 → R := fun i => (Fin.lastCases 1 r i) ^ 3
    let c := branchScrollRecoverWithUnit a v D
    let x' : R := ↑(X⁻¹)
    let s := branchScrollValue a (c.1 * x') 1 (c.2.2 * x')
    s 3 = x' ∧ ∀ i : Fin 3, r i ^ 3 * s 3 = s i.castSucc := by
  let v : Fin 4 → R := fun i => (Fin.lastCases 1 r i) ^ 3
  let c := branchScrollRecoverWithUnit a v D
  let x' : R := ↑(X⁻¹)
  let s := branchScrollValue a (c.1 * x') 1 (c.2.2 * x')
  have h := branchScrollValue_recoverWithUnit a v D hD hC
  have hx : c.2.1 * x' = 1 := by
    change c.2.1 * (↑(X⁻¹) : R) = 1
    rw [hX, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hs (i : Fin 4) : s i = v i * x' := by
    rw [← congrFun h i]
    change c.1 * x' + 1 * (a i).1 + (c.2.2 * x') * (a i).2 =
      (c.1 + c.2.1 * (a i).1 + c.2.2 * (a i).2) * x'
    rw [← hx]
    ring
  have hLast : s 3 = x' := by
    rw [hs]
    change (Fin.lastCases 1 r (Fin.last 3)) ^ 3 * x' = x'
    rw [Fin.lastCases_last, one_pow, one_mul]
  refine ⟨hLast, fun i => ?_⟩
  change r i ^ 3 * s 3 = s i.castSucc
  rw [hLast, hs]
  simp only [v, Fin.lastCases_castSucc]

/-- Conversely, the normalized branch equations give the affine diagonal
cubic equation and recover the reciprocal of the chosen branch section. -/
theorem branchScroll_diagonalCubic_of_radicals_overRing (a : Fin 4 → R × R) (r : Fin 3 → R)
    (D : Rˣ) (hD : branchScrollMinor a 0 1 2 = ↑D)
    (y u : R) (S : Rˣ) (hS : branchScrollValue a u 1 y 3 = ↑S)
    (hr : ∀ i : Fin 3, r i ^ 3 * (S : R) = branchScrollValue a u 1 y i.castSucc) :
    let v : Fin 4 → R := fun i => (Fin.lastCases 1 r i) ^ 3
    (∑ i, branchScrollDiagonalCoefficients a i * v i = 0) ∧
      branchScrollRecoverWithUnit a v D = (u * (↑(S⁻¹) : R), ↑(S⁻¹), y * (↑(S⁻¹) : R)) := by
  let d : R := ↑(S⁻¹)
  let v : Fin 4 → R := fun i => (Fin.lastCases 1 r i) ^ 3
  have hOne : (S : R) * d = 1 := by
    change (↑S : R) * ↑(S⁻¹) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hs (i : Fin 4) : branchScrollValue a (u * d) d (y * d) i =
      branchScrollValue a u 1 y i * d := by
    unfold branchScrollValue
    ring
  have hv : v = branchScrollValue a (u * d) d (y * d) := by
    funext i
    rw [hs]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (Fin.lastCases 1 r (Fin.last 3)) ^ 3 = branchScrollValue a u 1 y 3 * d
      rw [Fin.lastCases_last, one_pow, hS, hOne]
    · change (Fin.lastCases 1 r j.castSucc) ^ 3 = branchScrollValue a u 1 y j.castSucc * d
      rw [Fin.lastCases_castSucc, ← hr, mul_assoc, hOne, mul_one]
  change (∑ i, branchScrollDiagonalCoefficients a i * v i = 0) ∧
    branchScrollRecoverWithUnit a v D = (u * d, d, y * d)
  rw [hv]
  exact ⟨branchScrollValue_diagonalRelation a (u * d) d (y * d),
    branchScrollRecoverWithUnit_value a (u * d) d (y * d) D hD⟩

theorem branchScrollRecoverWithUnit_x_eq {K : Type*} [Field K]
    (a : Fin 4 → K × K) (v : Fin 4 → K) (hD : branchScrollMinor a 0 1 2 ≠ 0) :
    (branchScrollRecoverWithUnit a v (Units.mk0 (branchScrollMinor a 0 1 2) hD)).2.1 =
      branchScrollRecoverX a v := by
  simp [branchScrollRecoverWithUnit, branchScrollRecoverX, div_eq_mul_inv, mul_comm]

theorem branchScrollRecoverX_smul {K : Type*} [Field K]
    (a : Fin 4 → K × K) (v : Fin 4 → K) (s : K) :
    branchScrollRecoverX a (fun i => s * v i) = s * branchScrollRecoverX a v := by
  simp only [branchScrollRecoverX, div_eq_mul_inv]
  ring

end

end Uniruledness.AbelianCover
