import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Viewing two affine parameters as successive rational functions
-/

namespace Uniruledness.AbelianCover

open Polynomial

noncomputable section

variable (K : Type*) [Field K]

private def parameterOrder : Fin 2 ≃ Option (Fin 1) where
  toFun := ![none, some 0]
  invFun := fun i => i.elim 0 (fun _ => 1)
  left_inv := by decide
  right_inv := by decide

/-- The polynomial plane embeds into the rational functions of a line
over the rational-function field in the other coordinate. -/
def rationalPlaneFieldMap : MvPolynomial (Fin 2) K →ₐ[K] RatFunc (RatFunc K) :=
  let e := (MvPolynomial.renameEquiv K parameterOrder).trans (MvPolynomial.optionEquivRight K (Fin 1))
  let f := MvPolynomial.mapAlgHom (IsScalarTower.toAlgHom K (Polynomial K) (RatFunc K))
  let g := (MvPolynomial.uniqueAlgEquiv (RatFunc K) (Fin 1)).restrictScalars K
  (IsScalarTower.toAlgHom K (Polynomial (RatFunc K)) (RatFunc (RatFunc K))).comp
    (g.toAlgHom.comp (f.comp e.toAlgHom))

theorem rationalPlaneFieldMap_injective : Function.Injective (rationalPlaneFieldMap K) := by
  apply (RatFunc.algebraMap_injective (RatFunc K)).comp
  apply (MvPolynomial.uniqueAlgEquiv (RatFunc K) (Fin 1)).injective.comp
  apply (MvPolynomial.map_injective _ (RatFunc.algebraMap_injective K)).comp
  exact ((MvPolynomial.renameEquiv K parameterOrder).trans
    (MvPolynomial.optionEquivRight K (Fin 1))).injective

variable {K} {R F : Type*} [CommRing R] [Field F] [Algebra K R] [Algebra K F]

/-- An injective algebra map into a field stays injective after a nonzero
denominator is inverted in the source. -/
theorem injective_algHom_liftAway (f : R →ₐ[K] F) (hf : Function.Injective f)
    (x : R) (hx : x ≠ 0) :
    ∃ g : Localization.Away x →ₐ[K] F, Function.Injective g ∧
      g.comp (IsScalarTower.toAlgHom K R (Localization.Away x)) = f := by
  have hunit : IsUnit (f x) := isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hf).mpr hx)
  let g : Localization.Away x →ₐ[K] F := IsLocalization.Away.liftAlgHom x (f := f) hunit
  have hg (r : R) : g (algebraMap R (Localization.Away x) r) = f r :=
    IsLocalization.Away.lift_eq x hunit r
  refine ⟨g, ?_, AlgHom.ext hg⟩
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers x) g.toRingHom).mpr
  intro r s
  change _ = _ ↔ g (algebraMap R (Localization.Away x) r) =
    g (algebraMap R (Localization.Away x) s)
  rw [hg, hg]
  exact ⟨fun h => (hg r).symm.trans ((congrArg g h).trans (hg s)), fun h => congrArg _ (hf h)⟩

end

end Uniruledness.AbelianCover
