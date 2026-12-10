import Uniruledness.AbelianCover.FermatSecantDominance
import Mathlib.AlgebraicGeometry.FunctionField

/-!
# The dominant affine secant morphism
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry

noncomputable section

universe u

variable {K : Type u} [Field K] [CharZero K]

/-- The secant parameters are defined on a principal open of the affine plane. -/
def fermatSecantParameterInclusion (ξ : K) :
    Spec (CommRingCat.of (FermatSecantParameterOpen ξ)) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin 2) K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) K) (FermatSecantParameterOpen ξ)))

instance (ξ : K) : IsOpenImmersion (fermatSecantParameterInclusion ξ) :=
  IsOpenImmersion.of_isLocalization (fermatAffineSecantPolynomial ξ 3)

/-- The regular map to the chart of the Fermat surface with fourth coordinate one. -/
def fermatSecantAffineMorphism {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    Spec (CommRingCat.of (FermatSecantParameterOpen ξ)) ⟶ Spec (CommRingCat.of (FermatAffineChart (K := K))) :=
  Spec.map (CommRingCat.ofHom (fermatSecantAffineChartHom hξ).toRingHom)

theorem fermatSecantAffineMorphism_isDominant {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    IsDominant (fermatSecantAffineMorphism hξ) := by
  constructor
  change DenseRange (PrimeSpectrum.comap (fermatSecantAffineChartHom hξ).toRingHom)
  have hf : Function.Injective (fermatSecantAffineChartHom hξ).toRingHom :=
    fermatSecantAffineChartHom_injective K hξ
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot _).mp hf]
  exact bot_le

end

end Uniruledness.AbelianCover
