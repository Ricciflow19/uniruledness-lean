import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Standard affine charts of a polynomial projective spectrum
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

noncomputable section

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {I : Type u} [DecidableEq I] (R : Type u) [CommRing R] (i : I)

private abbrev G := MvPolynomial.homogeneousSubmodule I R
private abbrev P := MvPolynomial {j : I // j ≠ i} R
private abbrev A := MvPolynomial I R
private abbrev t : A R := MvPolynomial.X i

/-- The degree-zero coordinate ring of the standard open at a variable. -/
abbrev ProjectiveCoordinateRing := Away (G R) (t R i)

/-- The ratio of a homogeneous coordinate to the chosen chart coordinate. -/
def projectiveCoordinateRatio (j : I) : ProjectiveCoordinateRing R i :=
  Away.mk (G R) (MvPolynomial.isHomogeneous_X _ _) 1 (MvPolynomial.X j)
    (MvPolynomial.isHomogeneous_X _ _)

private def coefficientZero : R →+* G (I := I) R 0 where
  toFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ _⟩
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_mul' a b := Subtype.ext (map_mul MvPolynomial.C a b)
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_add' a b := Subtype.ext (map_add MvPolynomial.C a b)

/-- The inclusion of the coefficient ring into the chart. -/
def projectiveCoordinateConstant : R →+* ProjectiveCoordinateRing R i :=
  (fromZeroRingHom (G R) _).comp (coefficientZero R)

private def toChart : P R i →+* ProjectiveCoordinateRing R i :=
  MvPolynomial.eval₂Hom (projectiveCoordinateConstant R i) (fun j => projectiveCoordinateRatio R i j)

private def removeCoordinate (j : I) : P R i :=
  if h : j = i then 1 else MvPolynomial.X ⟨j, h⟩

private def dehom : A (I := I) R →+* P R i :=
  (MvPolynomial.aeval (removeCoordinate R i)).toRingHom

private theorem dehom_coordinate : dehom R i (t R i) = 1 := by
  change MvPolynomial.aeval (removeCoordinate R i) (MvPolynomial.X i) = 1
  simp [removeCoordinate]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A homogeneous polynomial in the standard chart is its
dehomogenization divided by the corresponding power of the coordinate. -/
theorem projectiveCoordinate_dehomogenize (n : ℕ) (q : A (I := I) R) (hq : q.IsHomogeneous n) :
    toChart R i (dehom R i q) =
      Away.mk (G R) (MvPolynomial.isHomogeneous_X _ _) n q (by simpa using hq) := by
  let W := ProjectiveCoordinateRing R i
  let D := Localization.Away (t R i)
  let m : W →+* D := algebraMap W D
  let e : A (I := I) R →+* D := algebraMap (A R) D
  let c := e.comp (MvPolynomial.C : R →+* A R)
  let z (j : I) := e (MvPolynomial.X j)
  let u : Dˣ := (IsLocalization.Away.algebraMap_isUnit (t R i)).unit
  let v : D := ↑u⁻¹
  have hu : (u : D) = e (t R i) := IsUnit.unit_spec _
  have hv : v * (u : D) = 1 := by
    change (↑u⁻¹ : D) * ↑u = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hPow (n : ℕ) (q : A (I := I) R) (hq : q ∈ G R (n • 1)) :
      m (Away.mk (G R) (MvPolynomial.isHomogeneous_X _ _) n q hq) * (u : D) ^ n = e q := by
    rw [hu]
    change m (Away.mk (G R) (MvPolynomial.isHomogeneous_X _ _) n q hq) *
      (algebraMap (A R) D (t R i)) ^ n = e q
    rw [← map_pow]
    change algebraMap W D (Away.mk (G R) (MvPolynomial.isHomogeneous_X _ _) n q hq) *
      algebraMap (A R) D ((t R i) ^ n) = algebraMap (A R) D q
    rw [HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec D _ _
  have hRatio (j : I) : m (projectiveCoordinateRatio R i j) = v * z j := by
    have h := hPow 1 (MvPolynomial.X j) (by simpa using (MvPolynomial.isHomogeneous_X R j))
    rw [pow_one] at h
    calc
      _ = v * (m (projectiveCoordinateRatio R i j) * (u : D)) := by
        rw [mul_comm (m _), ← mul_assoc, hv, one_mul]
      _ = _ := by rw [show m (projectiveCoordinateRatio R i j) * (u : D) = z j from h]
  have hConst (r : R) : m (projectiveCoordinateConstant R i r) = c r := by
    change (algebraMap W D) (algebraMap (G R 0) W (coefficientZero R r)) = _
    rw [← IsScalarTower.algebraMap_apply (G R 0) W D]
    rfl
  have hEval : m.comp ((toChart R i).comp (dehom R i)) = MvPolynomial.eval₂Hom c (v • z) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change m (toChart R i (dehom R i (MvPolynomial.C r))) = _
      rw [show dehom R i (MvPolynomial.C r) = MvPolynomial.C r from MvPolynomial.aeval_C _ _,
        toChart, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
      exact hConst r
    · intro j
      change m (toChart R i (dehom R i (MvPolynomial.X j))) = _
      rw [show dehom R i (MvPolynomial.X j) = removeCoordinate R i j from
        MvPolynomial.aeval_X (removeCoordinate R i) j, MvPolynomial.eval₂Hom_X']
      by_cases h : j = i
      · subst j
        simp only [removeCoordinate, dif_pos rfl, map_one]
        change 1 = v * z i
        calc
          1 = v * (u : D) := hv.symm
          _ = v * z i := congrArg (v * ·) hu
      · simp only [removeCoordinate, dif_neg h, toChart, MvPolynomial.eval₂Hom_X']
        exact hRatio j
  have hE : e = MvPolynomial.eval₂Hom c z := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact (MvPolynomial.eval₂Hom_C c z r).symm
    · intro j
      exact (MvPolynomial.eval₂Hom_X' c z j).symm
  have hScale : MvPolynomial.eval₂Hom c (v • z) q = v ^ n * e q := by
    have h := (hq.map c).eval_smul v z
    rw [MvPolynomial.eval_map, MvPolynomial.eval_map] at h
    exact h.trans (congrArg (fun x : D => v ^ n * x) (DFunLike.congr_fun hE q).symm)
  apply (show Function.Injective m from HomogeneousLocalization.val_injective _)
  change (m.comp ((toChart R i).comp (dehom R i))) q = _
  rw [hEval, hScale, ← hPow n q (by simpa using hq),
    mul_comm _ ((u : D) ^ n), ← mul_assoc, ← mul_pow, hv, one_pow, one_mul]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Removing the chosen coordinate identifies its standard chart ring
with a polynomial ring in the other coordinates. -/
def projectiveCoordinateRingEquiv : P R i ≃+* ProjectiveCoordinateRing R i := by
  let W := ProjectiveCoordinateRing R i
  let q := dehom R i
  have hq : q (t R i) * (1 : P R i) = 1 := by
    change dehom R i (t R i) * (1 : P R i) = 1
    rw [dehom_coordinate R i, mul_one]
  let g : W →+* P R i :=
    (Localization.awayLift q (t R i) (isUnit_iff_exists_inv.mpr ⟨1, hq⟩)).comp
      (algebraMap W (Localization.Away (t R i)))
  have hEval (a : A (I := I) R) (n : ℕ) (ha : a.IsHomogeneous n) :
      g (toChart R i (q a)) = q a := by
    rw [projectiveCoordinate_dehomogenize R i n a ha]
    simp only [g, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
    exact (Localization.awayLift_mk q (t R i) a 1 hq n).trans (by rw [one_pow, mul_one])
  have hInv : g.comp (toChart R i) = RingHom.id (P R i) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h := hEval (MvPolynomial.C r) 0 (MvPolynomial.isHomogeneous_C I r)
      have hC : q (MvPolynomial.C r) = MvPolynomial.C r := MvPolynomial.aeval_C _ _
      rw [hC] at h
      exact h
    · intro j
      have h := hEval (MvPolynomial.X j.val) 1 (MvPolynomial.isHomogeneous_X R j.val)
      have hX : q (MvPolynomial.X j.val) = MvPolynomial.X j := by
        change MvPolynomial.aeval (removeCoordinate R i) (MvPolynomial.X j.val) = _
        rw [MvPolynomial.aeval_X, removeCoordinate, dif_neg j.property]
      rw [hX] at h
      exact h
  refine RingEquiv.ofBijective (toChart R i)
    ⟨(show Function.LeftInverse g (toChart R i) from DFunLike.congr_fun hInv).injective, ?_⟩
  intro b
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (G R) (MvPolynomial.isHomogeneous_X _ _) b
  exact ⟨q a, projectiveCoordinate_dehomogenize R i n a (by simpa using ha)⟩

theorem projectiveCoordinateRingEquiv_X (j : {j : I // j ≠ i}) :
    projectiveCoordinateRingEquiv R i (MvPolynomial.X j) = projectiveCoordinateRatio R i j :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem projectiveCoordinateRingEquiv_C (r : R) :
    projectiveCoordinateRingEquiv R i (MvPolynomial.C r) = projectiveCoordinateConstant R i r :=
  MvPolynomial.eval₂Hom_C _ _ _

end

end Uniruledness.AppendixA
