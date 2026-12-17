import Mathlib.Algebra.MvPolynomial.Equiv
import Uniruledness.AbelianCover.AffineFermatCurve
import Uniruledness.AbelianCover.FermatCubicEisenstein

/-!
# Integrality of the affine plane Fermat curve
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

universe u v w

variable (K : Type u) [Field K] [CharZero K]

/-- Renaming the affine coordinates carries the Fermat quotient to the
same quotient on the new coordinate set. -/
def affineFermatRenameEquiv {I : Type v} {J : Type w} [Fintype I] [Fintype J] (e : I ≃ J) :
    AffineFermatRing K I ≃ₐ[K] AffineFermatRing K J := by
  let r := MvPolynomial.renameEquiv K e
  have hEq : r (affineFermatEquation K I) = affineFermatEquation K J := by
    rw [affineFermatEquation, affineFermatEquation, map_add, map_one, map_sum]
    congr 1
    simp only [r, map_pow, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    exact Equiv.sum_comp e (fun j : J => (MvPolynomial.X j : MvPolynomial J K) ^ 3)
  apply Ideal.quotientEquivAlg _ _ r
  rw [Ideal.map_span, Set.image_singleton]
  change Ideal.span {affineFermatEquation K J} = Ideal.span {r (affineFermatEquation K I)}
  rw [hEq]

theorem affineFermatRenameEquiv_coordinate {I : Type v} {J : Type w} [Fintype I] [Fintype J]
    (e : I ≃ J) (i : I) :
    affineFermatRenameEquiv K e (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
      Ideal.Quotient.mk _ (MvPolynomial.X (e i)) := by
  rw [affineFermatRenameEquiv, Ideal.quotientEquivAlg_mk]
  change Ideal.Quotient.mk _ (MvPolynomial.rename e (MvPolynomial.X i)) = _
  rw [MvPolynomial.rename_X]

private def affineFermatIteratedEquiv :
    MvPolynomial (Fin 2) K ≃+* Polynomial (Polynomial K) :=
  (MvPolynomial.finSuccEquiv K 1).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv)

private theorem affineFermatIteratedEquiv_X_zero :
    affineFermatIteratedEquiv K (MvPolynomial.X 0) = Polynomial.X := by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X 0)) = _
  rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]

private theorem affineFermatIteratedEquiv_X_one :
    affineFermatIteratedEquiv K (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X (0 : Fin 1).succ)) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  congr 1
  change MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 1 => Polynomial.X) (MvPolynomial.X 0) = _
  simp

/-- Eisenstein at the simple factor `X + 1` gives irreducibility over
every characteristic-zero ground field. -/
theorem affineFermatEquation_irreducible :
    Irreducible (affineFermatEquation K (Fin 2)) := by
  let e := affineFermatIteratedEquiv K
  apply (MulEquiv.irreducible_iff (f := e.toMulEquiv)).mp
  change Irreducible (affineFermatIteratedEquiv K (affineFermatEquation K (Fin 2)))
  rw [affineFermatEquation, Fin.sum_univ_two, map_add, map_one, map_add, map_pow, map_pow,
    affineFermatIteratedEquiv_X_zero, affineFermatIteratedEquiv_X_one]
  simpa only [map_add, map_pow, map_one, add_assoc, add_left_comm, add_comm] using
    (fermatCubic_secondConstant_prime K).irreducible

instance affineFermatCurve_isDomain : IsDomain (AffineFermatRing K (Fin 2)) := by
  have h := (affineFermatEquation_irreducible K).prime
  letI : (Ideal.span ({affineFermatEquation K (Fin 2)} : Set (MvPolynomial (Fin 2) K))).IsPrime :=
    (Ideal.span_singleton_prime h.ne_zero).mpr h
  infer_instance

/-- The affine rings of the Fermat plane cubic are integral in any labeling. -/
theorem affineFermatRing_isDomain {J : Type v} [Fintype J] (hJ : Fintype.card J = 2) :
    IsDomain (AffineFermatRing K J) := by
  let e := affineFermatRenameEquiv K (Fintype.equivFinOfCardEq hJ)
  exact Function.Injective.isDomain e.toRingHom e.injective

end

end Uniruledness.AbelianCover
