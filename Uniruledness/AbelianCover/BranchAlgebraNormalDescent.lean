import Uniruledness.AbelianCover.AffineNormalDescent
import Uniruledness.AbelianCover.BranchAlgebraLocalization
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# Normality of character algebras from normal affine restrictions
-/

namespace Uniruledness.AbelianCover

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

/-- Normality of a localized branch model gives normality of the associated
principal localization of the original character algebra. -/
theorem branchAlgebra_away_isIntegrallyClosed (f : A) [IsLocalization.Away f S]
    (hinj : Function.Injective (algebraMap A S)) (s : Fin 4 → A)
    [IsIntegrallyClosed (BranchAlgebra (algebraMap A S ∘ s))] :
    IsIntegrallyClosed (Localization.Away (algebraMap A (BranchAlgebra s) f)) := by
  letI := (branchAlgebraMap (algebraMap A S) s).toAlgebra
  letI := branchAlgebraMap_isLocalizationAway f hinj s
  let e := IsLocalization.algEquiv (Submonoid.powers (algebraMap A (BranchAlgebra s) f))
    (BranchAlgebra (algebraMap A S ∘ s))
    (Localization.Away (algebraMap A (BranchAlgebra s) f))
  exact IsIntegrallyClosed.of_equiv e.toRingEquiv

/-- A principal normal restriction above every base prime is enough to
prove normality of the whole affine branch model. -/
theorem branchAlgebra_isIntegrallyClosed_of_away (s : Fin 4 → A) [IsDomain (BranchAlgebra s)]
    (hCover : ∀ p : PrimeSpectrum A,
      ∃ f : A, f ∉ p.asIdeal ∧
        IsIntegrallyClosed (Localization.Away (algebraMap A (BranchAlgebra s) f))) :
    IsIntegrallyClosed (BranchAlgebra s) := by
  apply affine_isIntegrallyClosed_of_away
  intro M hM
  letI : M.IsMaximal := hM
  let p : PrimeSpectrum A :=
    ⟨M.comap (algebraMap A (BranchAlgebra s)), Ideal.IsPrime.comap _ inferInstance⟩
  obtain ⟨f, hf, hfNormal⟩ := hCover p
  exact ⟨algebraMap A (BranchAlgebra s) f, hf, hfNormal⟩

end Uniruledness.AbelianCover
