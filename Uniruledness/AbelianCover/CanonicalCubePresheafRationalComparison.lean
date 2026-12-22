import Uniruledness.AbelianCover.NormalizationCanonicalCubeRationalMap
import Uniruledness.AbelianCover.SchemeCanonicalCubeRestriction

/-!
# Rational evaluation of actual canonical cube presheaf sections
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite

universe u

noncomputable section

variable (K : Type u) [CommRing K] (X : Scheme.{u}) [IsIntegral X]
variable (L : Type u) [Field L] [Algebra X.functionField L] (f : X ⟶ Spec (CommRingCat.of K))

private abbrev p := fieldNormalizationMap X L
private abbrev g := p X L ≫ f
private abbrev M (n : ℕ) := schemeCanonicalCubePresheaf K (g K X L f) n
private abbrev A (U : X.Opens) := (normalizationSectionsOverBase K X L f).obj (op U)

set_option maxHeartbeats 6700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Rational evaluation after restriction of an actual canonical cube
section agrees with evaluation on the larger preimage open. -/
theorem normalizationCanonicalCubePresheaf_eval_restrict (n : ℕ)
    (U V : X.Opens) [Nonempty U] [Nonempty V] (h : V ≤ U)
    (x : (M K X L f n).obj (op (p X L ⁻¹ᵁ U))) :
    letI := normalizationFieldGroundAlgebra K X L f
    normalizationCanonicalCubeRationalMap K X L f n V
      (((M K X L f n).map (homOfLE ((p X L).preimage_mono h)).op).hom x) =
        normalizationCanonicalCubeRationalMap K X L f n U x := by
  letI := normalizationFieldGroundAlgebra K X L f
  let j := (homOfLE ((p X L).preimage_mono h)).op
  let q : A K X L f U →ₐ[K] A K X L f V := ((normalizationSectionsOverBase K X L f).map (homOfLE h).op).hom
  let Φ := normalizationCanonicalCubeRationalMap K X L f n V
  have hx : ((M K X L f n).map j).hom x = canonicalCubeOfAlgHom n q x :=
    schemeCanonicalCubePresheaf_map_apply K (g K X L f) n j x
  exact (congrArg Φ hx).trans (normalizationCanonicalCubeRationalMap_restrict K X L f n U V h x)

set_option maxHeartbeats 6200000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a framed nonempty affine preimage, equality of the rational
images detects equality of actual canonical cube sections. -/
theorem normalizationCanonicalCubePresheaf_eval_injective [FiniteDimensional X.functionField L]
    (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) {n : ℕ}
    (b : Module.Basis (Fin n) (A K X L f U) Ω[A K X L f U⁄K]) :
    letI := normalizationFieldGroundAlgebra K X L f
    Function.Injective (fun x : (M K X L f n).obj (op (p X L ⁻¹ᵁ U)) =>
      normalizationCanonicalCubeRationalMap K X L f n U x) := by
  letI := normalizationFieldGroundAlgebra K X L f
  exact normalizationCanonicalCubeRationalMap_injective K X L f U hU b

end

end Uniruledness.AbelianCover
