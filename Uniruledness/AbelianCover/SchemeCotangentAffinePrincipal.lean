import Uniruledness.AbelianCover.SchemeCotangentAffineGround
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Relative cotangent localization on an actual principal open
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite

universe u

noncomputable section

variable (K : Type u) [CommRing K] (A : CommRingCat.{u}) [Algebra K A]

/-- Sections of the affine structure sheaf with their induced ground algebra. -/
abbrev AffineGroundSections (U : (Spec A).Opens) :=
  (schemeSectionsOver K (Spec.map (CommRingCat.ofHom (algebraMap K A)))).obj (op U)

local instance affineGroundSectionsAlgebra (U : (Spec A).Opens) :
    Algebra A (AffineGroundSections K A U) :=
  inferInstanceAs (Algebra A ((Spec.structureSheaf A).presheaf.obj (op U)))

set_option maxHeartbeats 2700000 in
set_option backward.isDefEq.respectTransparency false in
local instance affineGroundSectionsTower (U : (Spec A).Opens) :
    IsScalarTower K A (AffineGroundSections K A U) := by
  let B := AffineGroundSections K A U
  apply IsScalarTower.of_algebraMap_eq'
  have h : CommRingCat.ofHom (algebraMap K B) =
      CommRingCat.ofHom (algebraMap K A) ≫ CommRingCat.ofHom (algebraMap A B) := by
    change schemeSectionsGroundHom K (Spec.map (CommRingCat.ofHom (algebraMap K A))) U =
      CommRingCat.ofHom (algebraMap K A) ≫
        CommRingCat.ofHom (algebraMap A ((Spec.structureSheaf A).presheaf.obj (op U)))
    rw [schemeSectionsGroundHom_affine, Scheme.toOpen_eq] <;> simp only [Category.assoc]
  exact CommRingCat.hom_ext_iff.mp h

private theorem affineGroundBasicOpen_isLocalization (r : A) :
    letI := affineGroundSectionsAlgebra K A (PrimeSpectrum.basicOpen r)
    IsLocalization.Away r (AffineGroundSections K A (PrimeSpectrum.basicOpen r)) := by
  letI := affineGroundSectionsAlgebra K A (PrimeSpectrum.basicOpen r)
  exact inferInstanceAs (IsLocalization.Away r
    ((Spec.structureSheaf A).presheaf.obj (op (PrimeSpectrum.basicOpen r))))

/-- The canonical map from the coordinate differentials to the
differentials of the actual section ring on a principal open. -/
def affineBasicOpenCotangentMap (r : A) :
    letI := affineGroundSectionsAlgebra K A (PrimeSpectrum.basicOpen r)
    Ω[A⁄K] →ₗ[A] Ω[AffineGroundSections K A (PrimeSpectrum.basicOpen r)⁄K] := by
  letI := affineGroundSectionsAlgebra K A (PrimeSpectrum.basicOpen r)
  letI := affineGroundSectionsTower K A (PrimeSpectrum.basicOpen r)
  exact KaehlerDifferential.map K K A (AffineGroundSections K A (PrimeSpectrum.basicOpen r))

/-- The actual relative differential module on a principal open is the
localization of the coordinate-ring differential module. -/
theorem affineBasicOpenCotangentMap_isLocalized (r : A) :
    letI := affineGroundSectionsAlgebra K A (PrimeSpectrum.basicOpen r)
    IsLocalizedModule (Submonoid.powers r) (affineBasicOpenCotangentMap K A r) := by
  letI := affineGroundSectionsAlgebra K A (PrimeSpectrum.basicOpen r)
  letI := affineGroundSectionsTower K A (PrimeSpectrum.basicOpen r)
  letI := affineGroundBasicOpen_isLocalization K A r
  exact KaehlerDifferential.isLocalizedModule_map K A
    (AffineGroundSections K A (PrimeSpectrum.basicOpen r)) (Submonoid.powers r)

end

end Uniruledness.AbelianCover
