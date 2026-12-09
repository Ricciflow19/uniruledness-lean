import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Flat.TorsionFree
import Uniruledness.AbelianCover.SchemeCotangentPresheaf

/-!
# Smooth affine cotangent modules embed in the rational cotangent module
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite

universe u

noncomputable section

variable (K A F : Type*) [CommRing K] [CommRing A] [IsDomain A] [Field F]
variable [Algebra K A] [Algebra K F] [Algebra A F] [IsScalarTower K A F] [IsFractionRing A F]

/-- On a formally smooth domain, the relative Kähler differential
module has no torsion and injects into its fraction-field localization. -/
theorem smoothCotangentFractionField_injective [Algebra.FormallySmooth K A] :
    Function.Injective (KaehlerDifferential.map K K A F) := by
  let D := KaehlerDifferential.map K K A F
  letI : IsLocalizedModule (nonZeroDivisors A) D :=
    KaehlerDifferential.isLocalizedModule_map K A F (nonZeroDivisors A)
  intro x y h
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors A) D).mp h
  have hs₀ : (s : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.property
  exact smul_right_injective Ω[A⁄K] hs₀ (by simpa only [Submonoid.smul_def] using hs)

variable (k : Type u) [CommRing k] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of k))

set_option maxHeartbeats 3900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The section ring of any affine open in a smooth scheme over an
affine ground scheme is smooth with its actual ground algebra. -/
theorem smoothSchemeAffineGroundSections [Smooth g] (U : X.Opens) (hU : IsAffineOpen U) :
    Algebra.Smooth k ((schemeSectionsOver k g).obj (op U)) := by
  apply RingHom.smooth_algebraMap.mp
  change (schemeSectionsGroundHom k g U).hom.Smooth
  let e : U ≤ g ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of k)).Opens) := by simp
  have h₀ : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.Smooth :=
    RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)
  have h₁ : (g.appLE ⊤ U e).hom.Smooth := g.smooth_appLE (isAffineOpen_top (Spec (CommRingCat.of k))) hU e
  exact h₀.comp h₁

end

end Uniruledness.AbelianCover
