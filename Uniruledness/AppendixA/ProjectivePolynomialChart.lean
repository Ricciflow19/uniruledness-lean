import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Uniruledness.AppendixA.HomogeneousPolynomialAffineChart

/-!
# The standard polynomial chart of projective three-space
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

noncomputable section

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R]

private abbrev G := MvPolynomial.homogeneousSubmodule (Fin 4) R
private abbrev P := MvPolynomial (Fin 3) R

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ratios with respect to the fourth coordinate give the polynomial
coordinate ring of its standard open in projective space. -/
def projectiveFourthChartRingEquiv :
    P R ≃+* HomogeneousLocalization.Away (G R) (MvPolynomial.X 3) := by
  let f := GradedRingHom.id (G R)
  let A := HomogeneousLocalization.Away (G R) (MvPolynomial.X 3)
  let e : P R →+* A := polynomialQuotientVertexEval f
  let d : MvPolynomial (Fin 4) R →+* P R :=
    (MvPolynomial.aeval (Fin.lastCases (1 : P R) MvPolynomial.X)).toRingHom
  have hd : d (MvPolynomial.X 3) = 1 := by
    change MvPolynomial.aeval (Fin.lastCases (1 : P R) MvPolynomial.X) (MvPolynomial.X (Fin.last 3)) = _
    rw [MvPolynomial.aeval_X, Fin.lastCases_last]
  have hMul : d (MvPolynomial.X 3) * (1 : P R) = 1 := by simpa only [mul_one] using hd
  let g : A →+* P R := (Localization.awayLift d (MvPolynomial.X 3)
    (isUnit_iff_exists_inv.mpr ⟨1, hMul⟩)).comp (algebraMap A (Localization.Away (MvPolynomial.X 3)))
  have hEval (p : MvPolynomial (Fin 4) R) (n : ℕ) (hp : p.IsHomogeneous n) :
      g (e (d p)) = d p := by
    have h := polynomialQuotientVertexEval_dehomogenize f n p hp
    change e (d p) = _ at h
    rw [h]
    simp only [g, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
    have hLift := Localization.awayLift_mk d (MvPolynomial.X 3) p 1 hMul n
    exact hLift.trans (by rw [one_pow, mul_one])
  have he : g.comp e = RingHom.id (P R) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change g (e (MvPolynomial.C r)) = MvPolynomial.C r
      have h := hEval (MvPolynomial.C r) 0 (MvPolynomial.isHomogeneous_C _ _)
      have hC : d (MvPolynomial.C r) = MvPolynomial.C r := by
        change MvPolynomial.aeval (Fin.lastCases (1 : P R) MvPolynomial.X) (MvPolynomial.C r) = _
        rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [hC] at h
      exact h
    · intro i
      change g (e (MvPolynomial.X i)) = MvPolynomial.X i
      have h := hEval (MvPolynomial.X i.castSucc) 1 (MvPolynomial.isHomogeneous_X _ _)
      have hX : d (MvPolynomial.X i.castSucc) = MvPolynomial.X i := by
        change MvPolynomial.aeval (Fin.lastCases (1 : P R) MvPolynomial.X) (MvPolynomial.X i.castSucc) = _
        rw [MvPolynomial.aeval_X, Fin.lastCases_castSucc]
      rw [hX] at h
      exact h
  exact RingEquiv.ofBijective e
    ⟨(show Function.LeftInverse g e from DFunLike.congr_fun he).injective,
      polynomialQuotientVertexEval_surjective f (fun p => ⟨p, rfl⟩)⟩

theorem projectiveFourthChartRingEquiv_X (i : Fin 3) :
    projectiveFourthChartRingEquiv R (MvPolynomial.X i) =
      Away.mk (G R) (MvPolynomial.isHomogeneous_X _ _) 1 (MvPolynomial.X i.castSucc)
        (MvPolynomial.isHomogeneous_X _ _) := by
  have h := polynomialQuotientVertexEval_dehomogenize (GradedRingHom.id (G R)) 1
    (MvPolynomial.X i.castSucc) (MvPolynomial.isHomogeneous_X _ _)
  change projectiveFourthChartRingEquiv R
      (MvPolynomial.aeval (Fin.lastCases (1 : P R) MvPolynomial.X) (MvPolynomial.X i.castSucc)) = _ at h
  rw [MvPolynomial.aeval_X, Fin.lastCases_castSucc] at h
  exact h

theorem projectiveFourthChartRingEquiv_C (r : R) :
    projectiveFourthChartRingEquiv R (MvPolynomial.C r) =
      Away.mk (G R) (MvPolynomial.isHomogeneous_X _ _) 0 (MvPolynomial.C r)
        (MvPolynomial.isHomogeneous_C _ _) := by
  have h := polynomialQuotientVertexEval_dehomogenize (GradedRingHom.id (G R)) 0
    (MvPolynomial.C r) (MvPolynomial.isHomogeneous_C _ _)
  change projectiveFourthChartRingEquiv R
      (MvPolynomial.aeval (Fin.lastCases (1 : P R) MvPolynomial.X) (MvPolynomial.C r)) = _ at h
  rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] at h
  exact h

/-- The fourth standard open of projective three-space is affine three-space. -/
def projectiveFourthChartIso :
    (Proj.basicOpen (G R) (MvPolynomial.X 3)).toScheme ≅ Spec (CommRingCat.of (P R)) :=
  Proj.basicOpenIsoSpec (G R) (MvPolynomial.X 3) (MvPolynomial.isHomogeneous_X _ _) (by decide : 0 < 1) ≪≫
    Scheme.Spec.mapIso (projectiveFourthChartRingEquiv R).toCommRingCatIso.op

end

end Uniruledness.AppendixA
