import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Affine coordinates of a standard open of a homogeneous polynomial quotient
-/

namespace Uniruledness.AppendixA

open HomogeneousLocalization

universe u

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
variable {G : ℕ → Submodule R B} [GradedRing G]
variable (f : MvPolynomial.homogeneousSubmodule (Fin 4) R →+*ᵍ G)

private def vertex : B := f (MvPolynomial.X 3)

private theorem vertex_mem_one : vertex f ∈ G 1 :=
  f.map_mem (MvPolynomial.isHomogeneous_X _ _)

abbrev PolynomialQuotientVertexAway := Away G (vertex f)

/-- The affine coordinate ratios in the open where the fourth coordinate is invertible. -/
def polynomialQuotientVertexCoordinate (i : Fin 3) : PolynomialQuotientVertexAway f :=
  Away.mk G (vertex_mem_one f) 1 (f (MvPolynomial.X i.castSucc))
    (by simpa using f.map_mem (MvPolynomial.isHomogeneous_X R i.castSucc))

private def coefficientGradeZero : R →+* MvPolynomial.homogeneousSubmodule (Fin 4) R 0 where
  toFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ _⟩
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_mul' x y := Subtype.ext (map_mul MvPolynomial.C x y)
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_add' x y := Subtype.ext (map_add MvPolynomial.C x y)

/-- Constants in the standard open are pulled back from the coefficient ring. -/
def polynomialQuotientVertexConstant : R →+* PolynomialQuotientVertexAway f :=
  (fromZeroRingHom G _).comp (f.gradedZeroRingHom.comp coefficientGradeZero)

/-- The polynomial map given by the three coordinate ratios. -/
def polynomialQuotientVertexEval : MvPolynomial (Fin 3) R →+* PolynomialQuotientVertexAway f :=
  MvPolynomial.eval₂Hom (polynomialQuotientVertexConstant f) (polynomialQuotientVertexCoordinate f)

private def dehomogenize : MvPolynomial (Fin 4) R →+* MvPolynomial (Fin 3) R :=
  (MvPolynomial.aeval (Fin.lastCases (1 : MvPolynomial (Fin 3) R) MvPolynomial.X)).toRingHom

set_option maxRecDepth 2048 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A degree-\(n\) polynomial maps to its dehomogenization after division
by the \(n\)th power of the chart coordinate. -/
theorem polynomialQuotientVertexEval_dehomogenize (n : ℕ) (p : MvPolynomial (Fin 4) R)
    (hp : p.IsHomogeneous n) :
    polynomialQuotientVertexEval f (dehomogenize p) =
      Away.mk G (vertex_mem_one f) n (f p) (by simpa using f.map_mem hp) := by
  let W := PolynomialQuotientVertexAway f
  let T := Localization.Away (vertex f)
  let m : W →+* T := algebraMap W T
  let e : MvPolynomial (Fin 4) R →+* T := (algebraMap B T).comp f.toRingHom
  let c : R →+* T := e.comp MvPolynomial.C
  let z (i : Fin 4) := e (MvPolynomial.X i)
  let u : Tˣ := (IsLocalization.Away.algebraMap_isUnit (vertex f)).unit
  let v : T := (↑(u⁻¹) : T)
  have hu : (u : T) = algebraMap B T (vertex f) := IsUnit.unit_spec _
  have hv : v * (u : T) = 1 := by
    change (↑(u⁻¹) : T) * ↑u = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hz : z 3 = (u : T) := hu.symm
  have hRatio (i : Fin 3) : m (polynomialQuotientVertexCoordinate f i) = v * z i.castSucc := by
    have h : m (polynomialQuotientVertexCoordinate f i) * (u : T) = z i.castSucc := by
      let d : Submonoid.powers (vertex f) := ⟨vertex f ^ 1, ⟨1, rfl⟩⟩
      have hd : (d : B) = vertex f := pow_one _
      rw [hu, polynomialQuotientVertexCoordinate, HomogeneousLocalization.algebraMap_apply,
        Away.val_mk, Localization.mk_eq_mk']
      change IsLocalization.mk' (Localization.Away (vertex f)) (f (MvPolynomial.X i.castSucc)) d *
          algebraMap B (Localization.Away (vertex f)) (vertex f) =
        algebraMap B (Localization.Away (vertex f)) (f (MvPolynomial.X i.castSucc))
      calc
        _ = IsLocalization.mk' (Localization.Away (vertex f)) (f (MvPolynomial.X i.castSucc)) d *
            algebraMap B (Localization.Away (vertex f)) (d : B) :=
          congrArg (fun b : B => IsLocalization.mk' (Localization.Away (vertex f))
            (f (MvPolynomial.X i.castSucc)) d * algebraMap B (Localization.Away (vertex f)) b) hd.symm
        _ = _ := IsLocalization.mk'_spec (Localization.Away (vertex f)) _ d
    calc
      _ = v * (m (polynomialQuotientVertexCoordinate f i) * (u : T)) := by
        rw [mul_comm (m _), ← mul_assoc, hv, one_mul]
      _ = _ := by rw [h]
  have hConst (r : R) : m (polynomialQuotientVertexConstant f r) = c r := by
    change (algebraMap W T) (algebraMap (G 0) W (f.gradedZeroRingHom (coefficientGradeZero r))) = _
    rw [← IsScalarTower.algebraMap_apply (G 0) W T]
    rfl
  have hEval : m.comp ((polynomialQuotientVertexEval f).comp dehomogenize) =
      MvPolynomial.eval₂Hom c (v • z) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change m (polynomialQuotientVertexEval f (dehomogenize (MvPolynomial.C r))) = _
      have h : dehomogenize (MvPolynomial.C r) = MvPolynomial.C r := MvPolynomial.aeval_C _ _
      rw [h, polynomialQuotientVertexEval, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
      exact hConst r
    · intro i
      change m (polynomialQuotientVertexEval f (dehomogenize (MvPolynomial.X i))) = _
      have h : dehomogenize (MvPolynomial.X i) =
          Fin.lastCases (1 : MvPolynomial (Fin 3) R) MvPolynomial.X i := MvPolynomial.aeval_X _ _
      rw [h, MvPolynomial.eval₂Hom_X']
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.lastCases_last, map_one, map_one]
        change 1 = v * z 3
        rw [hz, hv]
      · rw [Fin.lastCases_castSucc, polynomialQuotientVertexEval, MvPolynomial.eval₂Hom_X']
        exact hRatio j
  have hE : e = MvPolynomial.eval₂Hom c z := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact (MvPolynomial.eval₂Hom_C c z r).symm
    · intro i
      exact (MvPolynomial.eval₂Hom_X' c z i).symm
  have hScale : MvPolynomial.eval₂Hom c (v • z) p = v ^ n * e p := by
    have h := (hp.map c).eval_smul v z
    rw [MvPolynomial.eval_map, MvPolynomial.eval_map] at h
    exact h.trans (congrArg (fun x : T => v ^ n * x) (DFunLike.congr_fun hE p).symm)
  have hAway : m (Away.mk G (vertex_mem_one f) n (f p) (by simpa using f.map_mem hp)) * (u : T) ^ n =
      e p := by
    rw [hu, ← map_pow, HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec T _ _
  apply (show Function.Injective m from HomogeneousLocalization.val_injective _)
  change (m.comp ((polynomialQuotientVertexEval f).comp dehomogenize)) p = _
  rw [hEval, hScale, ← hAway, mul_comm _ ((u : T) ^ n), ← mul_assoc, ← mul_pow, hv, one_pow, one_mul]

/-- For a surjective graded polynomial presentation, the three ratios
generate the standard affine chart over the coefficient ring. -/
theorem polynomialQuotientVertexEval_surjective (hf : Function.Surjective f) :
    Function.Surjective (polynomialQuotientVertexEval f) := by
  intro b
  obtain ⟨n, r, hr, rfl⟩ := Away.mk_surjective G (vertex_mem_one f) b
  obtain ⟨p, rfl⟩ := hf r
  let P := MvPolynomial.homogeneousSubmodule (Fin 4) R
  let a := DirectSum.decompose P p n
  have ha : f a = f p := by
    rw [f.map_directSumDecompose, DirectSum.decompose_of_mem_same G (by simpa using hr : f p ∈ G n)]
  refine ⟨dehomogenize a, ?_⟩
  rw [polynomialQuotientVertexEval_dehomogenize f n a a.property]
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, Away.val_mk, ha]

end

end Uniruledness.AppendixA
