import Uniruledness.AbelianCover.NormalizationCotangentRationalMap
import Uniruledness.AbelianCover.RelativeCanonicalCubeAlgebraMaps
import Uniruledness.AbelianCover.SchemeCanonicalCubePresheaf

/-!
# Actual canonical cubes in the common normalization field
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable (K : Type u) [CommRing K] {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of K))

set_option backward.isDefEq.respectTransparency false in
/-- The canonical cube presheaf on an open is the ordinary tensor
cube of the top relative wedge of its section ring. -/
theorem schemeCanonicalCubePresheaf_obj_eq (n : ℕ) (U : Y.Opensᵒᵖ) :
    ((schemeCanonicalCubePresheaf K g n).obj U : Type u) =
      RelativeCanonicalCube K ((schemeSectionsOver K g).obj U) n := rfl

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]
variable (f : X ⟶ Spec (CommRingCat.of K))

private abbrev Sections (U : X.Opens) := (normalizationSectionsOverBase K X L f).obj (op U)

/-- Evaluate the actual relative canonical cube of an affine
normalization open in the common function field. -/
def normalizationCanonicalCubeRationalMap (n : ℕ) (U : X.Opens) [Nonempty U] :
    letI := normalizationFieldGroundAlgebra K X L f
    RelativeCanonicalCube K (Sections K X L f U) n →ₛₗ[
      (normalizationSectionFieldAlgHom K X L f U).toRingHom] RelativeCanonicalCube K L n :=
  letI := normalizationFieldGroundAlgebra K X L f
  canonicalCubeOfAlgHom n (normalizationSectionFieldAlgHom K X L f U)

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the canonical cube in the common field commutes
with restriction from one affine normalization open to a smaller open. -/
theorem normalizationCanonicalCubeRationalMap_restrict (n : ℕ)
    (U V : X.Opens) [Nonempty U] [Nonempty V] (h : V ≤ U)
    (x : RelativeCanonicalCube K (Sections K X L f U) n) :
    letI := normalizationFieldGroundAlgebra K X L f
    normalizationCanonicalCubeRationalMap K X L f n V
      (canonicalCubeOfAlgHom n ((normalizationSectionsOverBase K X L f).map (homOfLE h).op).hom x) =
      normalizationCanonicalCubeRationalMap K X L f n U x := by
  letI := normalizationFieldGroundAlgebra K X L f
  let r := ((normalizationSectionsOverBase K X L f).map (homOfLE h).op).hom
  let q := normalizationSectionFieldAlgHom K X L f V
  let p := normalizationSectionFieldAlgHom K X L f U
  have he : q.comp r = p := by
    apply AlgHom.ext
    intro a
    change normalizationSectionsToField X L V
      ((fieldNormalization X L).presheaf.map (homOfLE ((fieldNormalizationMap X L).preimage_mono h)).op a) =
        normalizationSectionsToField X L U a
    exact ConcreteCategory.congr_hom (normalizationSectionsToField_restrict X L U V h) a
  calc
    _ = canonicalCubeOfAlgHom n (q.comp r) x := (DFunLike.congr_fun (canonicalCubeOfAlgHom_comp n r q) x).symm
    _ = _ := congrArg (fun a => canonicalCubeOfAlgHom n a x) he

end

end Uniruledness.AbelianCover
