import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Represent a point of a spectrum by a map to a field
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

universe u

variable {A B F : Type u} [CommRing A] [CommRing B] [Field F]

def affineFieldPoint (f : A →+* F) : Spec (CommRingCat.of A) :=
  ⟨RingHom.ker f, RingHom.ker_isPrime f⟩

theorem affineFieldPoint_comp (f : B →+* F) (g : A →+* B) :
    Spec.map (CommRingCat.ofHom g) (affineFieldPoint f) = affineFieldPoint (f.comp g) := by
  rfl

theorem affineFieldPoint_mem_basicOpen (f : A →+* F) (a : A) :
    affineFieldPoint f ∈ PrimeSpectrum.basicOpen a ↔ f a ≠ 0 := Iff.rfl

abbrev affinePointField (p : Spec (CommRingCat.of A)) :=
  FractionRing (A ⧸ p.asIdeal)

noncomputable instance (p : Spec (CommRingCat.of A)) : Field (affinePointField p) := by
  let _ := p.isPrime
  unfold affinePointField
  infer_instance

noncomputable def affinePointFieldMap (p : Spec (CommRingCat.of A)) : A →+* affinePointField p :=
  (algebraMap (A ⧸ p.asIdeal) (affinePointField p)).comp (Ideal.Quotient.mk p.asIdeal)

theorem affineFieldPoint_pointFieldMap (p : Spec (CommRingCat.of A)) :
    affineFieldPoint (affinePointFieldMap p) = p := by
  let _ := p.isPrime
  apply PrimeSpectrum.ext
  ext a
  change algebraMap (A ⧸ p.asIdeal) (affinePointField p) (Ideal.Quotient.mk p.asIdeal a) = 0 ↔
    a ∈ p.asIdeal
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h
    exact (IsFractionRing.injective (A ⧸ p.asIdeal) (affinePointField p)) (h.trans (map_zero _).symm)
  · intro h
    rw [h, map_zero]

end Uniruledness.AbelianCover
