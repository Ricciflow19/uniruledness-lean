import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
import Mathlib.RingTheory.OrderOfVanishing.Noetherian

/-!
# Orders as local lengths and their invariance under ring isomorphisms
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

noncomputable section

/-- The order defined by the length of a principal quotient is invariant
under a ring isomorphism, without a regularity assumption. -/
theorem ringOrder_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (x : R) : Ring.ord R x = Ring.ord S (e x) := by
  let I : Ideal R := Ideal.span {x}
  let J : Ideal S := Ideal.span {e x}
  have hJ : J = I.map e.toRingHom := by
    dsimp [I, J]
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let Q := R ⧸ I
  let P := S ⧸ J
  let f : Q ≃+* P := Ideal.quotientEquiv I J e hJ
  letI : Algebra Q P := f.toRingHom.toAlgebra
  let E : Q ≃ₗ[Q] P :=
    { f.toAddEquiv with
      map_smul' := fun r y => by
        change f (r * y) = f r * f y
        exact f.map_mul r y }
  have hR : Module.length R Q = Module.length Q Q :=
    Module.length_eq_of_surjective (R := Q) (S := R) (M := Q) Ideal.Quotient.mk_surjective
  have hS : Module.length S P = Module.length P P :=
    Module.length_eq_of_surjective (R := P) (S := S) (M := P) Ideal.Quotient.mk_surjective
  have hP : Module.length Q P = Module.length P P :=
    Module.length_eq_of_surjective (R := P) (S := Q) (M := P) f.surjective
  exact hR.trans (E.length_eq.trans (hP.trans hS.symm))

/-- At a codimension-one point of an integral locally Noetherian scheme,
the order of a nonzero stalk element agrees with the length of its
principal quotient. -/
theorem schemeOrder_algebraMap_eq_localLength {X : Scheme} [IsIntegral X]
    [IsLocallyNoetherian X] (x : X) (hx : Order.coheight x = 1)
    (a : X.presheaf.stalk x) (ha : a ≠ 0) :
    Scheme.ord (algebraMap (X.presheaf.stalk x) X.functionField a) x =
      ((Ring.ord (X.presheaf.stalk x) a).toNat : ℤ) := by
  letI : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  have hreg : a ∈ nonZeroDivisors (X.presheaf.stalk x) :=
    mem_nonZeroDivisors_iff_ne_zero.mpr ha
  have hfin : Ring.ord (X.presheaf.stalk x) a ≠ ⊤ := Ring.ord_ne_top hreg
  rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hx]
  change Multiplicative.toAdd (WithZero.unzeroD 1
    (Ring.ordFrac (X.presheaf.stalk x) (algebraMap (X.presheaf.stalk x) X.functionField a))) = _
  rw [Ring.ordFrac_eq_ord, Ring.ordMonoidWithZeroHom_eq_ord hreg]
  nth_rw 1 [← ENat.natCast_toNat hfin]
  simp

end

end Uniruledness.AbelianCover
