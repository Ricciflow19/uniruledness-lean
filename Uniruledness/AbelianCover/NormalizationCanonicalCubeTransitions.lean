import Uniruledness.AbelianCover.NormalizationCanonicalCubeRationalMap

/-!
# Detecting actual canonical frame transitions by rational evaluation
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite

universe u

noncomputable section

variable (K : Type u) [CommRing K] (X : Scheme.{u}) [IsIntegral X]
variable (L : Type u) [Field L] [Algebra X.functionField L] [FiniteDimensional X.functionField L]
variable (f : X ⟶ Spec (CommRingCat.of K))

private abbrev A (U : X.Opens) := (normalizationSectionsOverBase K X L f).obj (op U)
private abbrev res {U V : X.Opens} (h : V ≤ U) := ((normalizationSectionsOverBase K X L f).map (homOfLE h).op).hom

set_option maxHeartbeats 7600000 in
set_option backward.isDefEq.respectTransparency false in
/-- An equality of rational frame values up to a regular coefficient
gives the actual corresponding transition on a framed overlap. -/
theorem normalizationCanonicalCube_transition_of_rational {n : ℕ}
    (U V W : X.Opens) [Nonempty U] [Nonempty V] [Nonempty W]
    (hU : W ≤ U) (hV : W ≤ V) (hW : IsAffineOpen W)
    (b : Module.Basis (Fin n) (A K X L f W) Ω[A K X L f W⁄K])
    (s : RelativeCanonicalCube K (A K X L f U) n) (t : RelativeCanonicalCube K (A K X L f V) n)
    (c : A K X L f W)
    (he : letI := normalizationFieldGroundAlgebra K X L f
      normalizationCanonicalCubeRationalMap K X L f n V t =
        normalizationSectionFieldAlgHom K X L f W c • normalizationCanonicalCubeRationalMap K X L f n U s) :
    canonicalCubeOfAlgHom n (res K X L f hV) t = c • canonicalCubeOfAlgHom n (res K X L f hU) s := by
  letI := normalizationFieldGroundAlgebra K X L f
  let Φ := normalizationCanonicalCubeRationalMap K X L f n W
  have hΦ : Function.Injective Φ := normalizationCanonicalCubeRationalMap_injective K X L f W hW b
  apply hΦ
  rw [Φ.map_smulₛₗ, normalizationCanonicalCubeRationalMap_restrict K X L f n V W hV,
    normalizationCanonicalCubeRationalMap_restrict K X L f n U W hU]
  exact he

end

end Uniruledness.AbelianCover
