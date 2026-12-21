import Uniruledness.AbelianCover.FiniteFreeAlgebraFiberLength
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Rank of a finite free algebra modulo a maximal ideal of its base
-/

namespace Uniruledness.AbelianCover

open scoped TensorProduct

noncomputable section

variable (A B : Type*) [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
  [Module.Finite A B] [Module.Free A B]
  (m : Ideal A) [m.IsMaximal]

private abbrev F := A ⧸ m
private abbrev Q := B ⧸ m.map (algebraMap A B)

set_option maxHeartbeats 7500000 in
/-- Quotienting a finite free algebra by the extension of a maximal
ideal gives a vector space over the residue field of dimension equal
to the original free rank. -/
theorem finiteFreeAlgebra_quotient_finrank_eq :
    Module.finrank (F A m) (Q A B m) = Module.finrank A B := by
  letI : Field (F A m) := Ideal.Quotient.field m
  let eA : Q A B m ≃ₐ[A] F A m ⊗[A] B :=
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B m).restrictScalars A).trans
      (Algebra.TensorProduct.comm A B (F A m))
  let e : Q A B m ≃ₗ[F A m] (F A m ⊗[A] B) :=
    { eA.toAddEquiv with
      map_smul' := fun r x => by
        obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective r
        change eA ((algebraMap A (F A m)) a • x) = (algebraMap A (F A m)) a • eA x
        rw [IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul]
        exact eA.toLinearEquiv.map_smul a x }
  exact e.finrank_eq.trans Module.finrank_baseChange

section PolynomialBase

variable (K S : Type*) [Field K] [CommRing S] [Algebra (Polynomial K) S]
  [Algebra K S] [IsScalarTower K (Polynomial K) S]
  [Module.Finite (Polynomial K) S] [Module.Free (Polynomial K) S] (a : K)

private abbrev pointIdeal : Ideal (Polynomial K) := Ideal.span {Polynomial.X - Polynomial.C a}

local instance pointIdeal_maximal : (pointIdeal K a).IsMaximal := by
  change (Ideal.span {Polynomial.X - Polynomial.C a} : Ideal (Polynomial K)).IsMaximal
  rw [← Polynomial.ker_evalRingHom]
  apply RingHom.ker_isMaximal_of_surjective
  intro r
  exact ⟨Polynomial.C r,Polynomial.eval_C⟩

/-- The fiber quotient at any ground-field point of an affine line
has ground-field dimension equal to the finite free algebra's rank. -/
theorem finiteFreePolynomialAlgebra_quotient_finrank_eq :
    Module.finrank K (S ⧸ (pointIdeal K a).map (algebraMap (Polynomial K) S)) =
      Module.finrank (Polynomial K) S := by
  let m := pointIdeal K a
  letI : Field (Polynomial K ⧸ m) := Ideal.Quotient.field m
  have hF : Module.finrank K (Polynomial K ⧸ m) = 1 := by
    rw [(Polynomial.quotientSpanXSubCAlgEquiv a).toLinearEquiv.finrank_eq,Module.finrank_self]
  letI : IsScalarTower K (Polynomial K ⧸ m) (S ⧸ m.map (algebraMap (Polynomial K) S)) :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      change Ideal.Quotient.mk (m.map (algebraMap (Polynomial K) S)) (algebraMap K S x) =
        Ideal.Quotient.mk (m.map (algebraMap (Polynomial K) S))
          (algebraMap (Polynomial K) S (algebraMap K (Polynomial K) x))
      rw [IsScalarTower.algebraMap_apply K (Polynomial K) S])
  rw [← Module.finrank_mul_finrank K (Polynomial K ⧸ m),hF,one_mul]
  exact finiteFreeAlgebra_quotient_finrank_eq (Polynomial K) S m

end PolynomialBase

end

end Uniruledness.AbelianCover
