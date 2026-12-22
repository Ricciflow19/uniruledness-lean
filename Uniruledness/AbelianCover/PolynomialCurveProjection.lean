import Uniruledness.AbelianCover.ClosedCurveAffineQuotient
import Uniruledness.AbelianCover.LocalizedFactorialPrimeOrders

/-!
# The cylinder over the image of an affine curve under a polynomial projection
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K]
variable (A : Type u) [CommRing A] [Algebra K A]

/-- The contracted prime in the coefficient algebra under the polynomial
projection of an affine curve. -/
def polynomialProjectionIdeal (p : Ideal (Polynomial A)) : Ideal A := p.comap Polynomial.C

instance polynomialProjectionIdeal_isPrime (p : Ideal (Polynomial A)) [p.IsPrime] :
    (polynomialProjectionIdeal A p).IsPrime := Ideal.IsPrime.comap Polynomial.C

/-- The quotient of the coefficient algebra embeds in the prime quotient
of the polynomial algebra. -/
def polynomialCoefficientQuotientMap (p : Ideal (Polynomial A)) :
    (A ⧸ polynomialProjectionIdeal A p) →ₐ[K] (Polynomial A ⧸ p) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K p).comp (IsScalarTower.toAlgHom K A (Polynomial A)))
    (by
      intro a ha
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha)

theorem polynomialCoefficientQuotientMap_injective (p : Ideal (Polynomial A)) :
    Function.Injective (polynomialCoefficientQuotientMap K A p) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  ext x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk p (Polynomial.C a) = 0 ↔
    Ideal.Quotient.mk (polynomialProjectionIdeal A p) a ∈ (⊥ : _root_.Ideal (A ⧸ polynomialProjectionIdeal A p))
  rw [Ideal.mem_bot,Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem]
  rfl

/-- The projected prime quotient has transcendence degree no larger
than that of the original curve. -/
theorem polynomialCoefficientQuotient_trdeg_le (p : Ideal (Polynomial A)) :
    Algebra.trdeg K (A ⧸ polynomialProjectionIdeal A p) ≤ Algebra.trdeg K (Polynomial A ⧸ p) :=
  trdeg_le_of_injective (polynomialCoefficientQuotientMap K A p)
    (polynomialCoefficientQuotientMap_injective K A p)

/-- The affine cylinder over the projected base is obtained by applying
the coefficient quotient to each polynomial coefficient. -/
def polynomialCylinderMap (p : Ideal (Polynomial A)) :
    Polynomial A →ₐ[K] Polynomial (A ⧸ polynomialProjectionIdeal A p) :=
  Polynomial.mapAlgHom (Ideal.Quotient.mkₐ K (polynomialProjectionIdeal A p))

/-- The cylinder is a genuine closed affine subscheme of the ambient
polynomial affine space. -/
theorem polynomialCylinderMap_surjective (p : Ideal (Polynomial A)) :
    Function.Surjective (polynomialCylinderMap K A p) :=
  Polynomial.map_surjective (Ideal.Quotient.mk (polynomialProjectionIdeal A p)) Ideal.Quotient.mk_surjective

theorem polynomialCylinderMap_C (p : Ideal (Polynomial A)) (a : A) :
    polynomialCylinderMap K A p (Polynomial.C a) =
      Polynomial.C (Ideal.Quotient.mk (polynomialProjectionIdeal A p) a) := Polynomial.map_C _

theorem polynomialCylinderMap_ker_le (p : Ideal (Polynomial A)) :
    RingHom.ker (polynomialCylinderMap K A p).toRingHom ≤ p := by
  change RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk _)) ≤ p
  rw [Polynomial.ker_mapRingHom,Ideal.mk_ker]
  exact Ideal.map_le_iff_le_comap.mpr le_rfl

/-- The image prime of the original curve in the cylinder. -/
def polynomialCylinderPrime (p : Ideal (Polynomial A)) :
    Ideal (Polynomial (A ⧸ polynomialProjectionIdeal A p)) :=
  p.map (polynomialCylinderMap K A p).toRingHom

instance polynomialCylinderPrime_isPrime (p : Ideal (Polynomial A)) [p.IsPrime] :
    (polynomialCylinderPrime K A p).IsPrime :=
  Ideal.map_isPrime_of_surjective (polynomialCylinderMap_surjective K A p)
    (polynomialCylinderMap_ker_le K A p)

/-- Pulling back the cylinder prime recovers exactly the original prime. -/
theorem polynomialCylinderPrime_comap (p : Ideal (Polynomial A)) :
    (polynomialCylinderPrime K A p).comap (polynomialCylinderMap K A p).toRingHom = p := by
  have hs : Function.Surjective (polynomialCylinderMap K A p).toRingHom :=
    polynomialCylinderMap_surjective K A p
  rw [polynomialCylinderPrime,Ideal.comap_map_of_surjective _ hs,← RingHom.ker_eq_comap_bot,
    sup_of_le_left (polynomialCylinderMap_ker_le K A p)]

/-- The curve prime over its projected base avoids every nonzero
constant of the base quotient. -/
theorem polynomialCylinderPrime_comap_C (p : Ideal (Polynomial A)) :
    (polynomialCylinderPrime K A p).comap Polynomial.C = ⊥ := by
  ext b
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
  change Polynomial.C (Ideal.Quotient.mk (polynomialProjectionIdeal A p) a) ∈
    polynomialCylinderPrime K A p ↔ _ ∈ (⊥ : _root_.Ideal (A ⧸ polynomialProjectionIdeal A p))
  rw [← polynomialCylinderMap_C K A p a]
  change Polynomial.C a ∈
    (polynomialCylinderPrime K A p).comap (polynomialCylinderMap K A p).toRingHom ↔ _
  rw [polynomialCylinderPrime_comap,Ideal.mem_bot,Ideal.Quotient.eq_zero_iff_mem]
  rfl

/-- The prime quotient of the cylinder is the original curve's
coordinate algebra, compatibly with the ground field. -/
def polynomialCylinderPrimeQuotientEquiv (p : Ideal (Polynomial A)) :
    (Polynomial A ⧸ p) ≃ₐ[K]
      (Polynomial (A ⧸ polynomialProjectionIdeal A p) ⧸ polynomialCylinderPrime K A p) := by
  let f := (Ideal.Quotient.mkₐ K (polynomialCylinderPrime K A p)).comp (polynomialCylinderMap K A p)
  have hf : Function.Surjective f :=
    Ideal.Quotient.mk_surjective.comp (polynomialCylinderMap_surjective K A p)
  have hk : RingHom.ker f.toRingHom = p := by
    ext a
    change Ideal.Quotient.mk (polynomialCylinderPrime K A p) (polynomialCylinderMap K A p a) = 0 ↔ a ∈ p
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change a ∈ (polynomialCylinderPrime K A p).comap (polynomialCylinderMap K A p).toRingHom ↔ _
    rw [polynomialCylinderPrime_comap]
  let g := Ideal.Quotient.liftₐ p f (fun a ha => RingHom.mem_ker.mp (hk.symm ▸ ha))
  have hg : Function.Injective g := by
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    ext x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    change f a = 0 ↔ Ideal.Quotient.mk p a ∈ (⊥ : _root_.Ideal (Polynomial A ⧸ p))
    rw [Ideal.mem_bot,Ideal.Quotient.eq_zero_iff_mem]
    exact SetLike.ext_iff.mp hk a
  have hgs : Function.Surjective g := by
    intro y
    obtain ⟨a,ha⟩ := hf y
    exact ⟨Ideal.Quotient.mk p a,ha⟩
  exact AlgEquiv.ofBijective g ⟨hg,hgs⟩

end

end Uniruledness.AbelianCover
