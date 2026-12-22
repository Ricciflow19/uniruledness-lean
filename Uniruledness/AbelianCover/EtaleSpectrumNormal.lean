import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Flat.TorsionFree
import Uniruledness.AbelianCover.EtaleNormality

/-!
# Normality from an étale morphism between affine schemes
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

universe u

/-- An integral affine scheme that is étale over the spectrum of a normal domain
has an integrally closed coordinate ring. -/
theorem etale_spectrum_isIntegrallyClosed (R S : Type u) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing S] [IsDomain S]
    (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) [Etale f] :
    IsIntegrallyClosed S := by
  let g : CommRingCat.of R ⟶ CommRingCat.of S := Spec.preimage f
  have hg : g.hom.Etale := by
    apply (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    change Etale (Spec.map (Spec.preimage f))
    rw [Spec.map_preimage]
    infer_instance
  let _ : Algebra R S := g.hom.toAlgebra
  let _ : Algebra.Etale R S := RingHom.etale_algebraMap.mp hg
  exact etale_domain_isIntegrallyClosed R S (FaithfulSMul.algebraMap_injective R S)

end Uniruledness.AbelianCover
