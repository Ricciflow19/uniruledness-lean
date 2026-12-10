import Mathlib.RingTheory.Etale.Kaehler
import Uniruledness.AbelianCover.RelativeCanonicalCubeAlgebraMaps
import Uniruledness.AbelianCover.TopExteriorPowerCubeBasis

/-!
# Canonical cube frames after localization
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential Module

universe u

noncomputable section

variable (K A B : Type u) [CommRing K] [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
variable (S : Submonoid A) [IsLocalization S B]

/-- Extend an affine differential basis to a localization using
relative differential base change. -/
def localizationCotangentBasis {I : Type*} (b : Basis I A Ω[A⁄K]) : Basis I B Ω[B⁄K] :=
  letI := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) S
  (b.baseChange B).map (tensorKaehlerEquivOfFormallyEtale K A B)

theorem localizationCotangentBasis_apply {I : Type*} (b : Basis I A Ω[A⁄K]) (i : I) :
    localizationCotangentBasis K A B S b i = KaehlerDifferential.map K K A B (b i) := by
  letI := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) S
  rw [localizationCotangentBasis, Basis.map_apply, Basis.baseChange_apply,
    tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical cube of the frame restricts to the canonical cube
of the localized frame. -/
theorem canonicalCubeOfAlgHom_localization_frame {n : ℕ} (b : Basis (Fin n) A Ω[A⁄K]) :
    canonicalCubeOfAlgHom n (IsScalarTower.toAlgHom K A B) (topExteriorPowerCubeEquiv b 1) =
      topExteriorPowerCubeEquiv (localizationCotangentBasis K A B S b) 1 := by
  rw [topExteriorPowerCubeEquiv_apply_one, topExteriorPowerCubeEquiv_apply_one,
    canonicalCubeOfAlgHom_wedges]
  have h : cotangentOfAlgHom (IsScalarTower.toAlgHom K A B) ∘ b = localizationCotangentBasis K A B S b := by
    funext i
    rw [Function.comp_apply, cotangentOfAlgebraMap_apply, localizationCotangentBasis_apply]
  rw [h]

set_option maxHeartbeats 4700000 in
set_option backward.isDefEq.respectTransparency false in
/-- On principal restrictions the coordinate of a cubed canonical
section is sent through the usual ring localization. -/
theorem canonicalCubeOfAlgHom_localization_coordinates {n : ℕ} (b : Basis (Fin n) A Ω[A⁄K])
    (x : RelativeCanonicalCube K A n) :
    (topExteriorPowerCubeEquiv (localizationCotangentBasis K A B S b)).symm
      (canonicalCubeOfAlgHom n (IsScalarTower.toAlgHom K A B) x) =
      algebraMap A B ((topExteriorPowerCubeEquiv b).symm x) := by
  let e := topExteriorPowerCubeEquiv b
  let E := topExteriorPowerCubeEquiv (localizationCotangentBasis K A B S b)
  let p := canonicalCubeOfAlgHom n (IsScalarTower.toAlgHom K A B)
  obtain ⟨a, rfl⟩ := e.surjective x
  have he : e a = a • e 1 := by rw [← e.map_smul, smul_eq_mul, mul_one]
  have hp : p (e a) = algebraMap A B a • E 1 := by
    rw [he, p.map_smulₛₗ]
    exact congrArg (fun y => algebraMap A B a • y) (canonicalCubeOfAlgHom_localization_frame K A B S b)
  change E.symm (p (e a)) = algebraMap A B (e.symm (e a))
  rw [hp, map_smul, E.symm_apply_apply, e.symm_apply_apply, smul_eq_mul, mul_one]

end

end Uniruledness.AbelianCover
