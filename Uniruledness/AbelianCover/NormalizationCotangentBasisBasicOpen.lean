import Mathlib.AlgebraicGeometry.AffineScheme
import Uniruledness.AbelianCover.CanonicalCubeLocalizationFrame
import Uniruledness.AbelianCover.NormalizationCotangentDeck

/-!
# Differential frames on the principal refinements of a normalization chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Module Opposite

universe u

noncomputable section

variable (K : Type u) [CommRing K] (X : Scheme.{u}) [IsIntegral X]
variable (L : Type u) [Field L] [Algebra X.functionField L]
variable (f : X ⟶ Spec (CommRingCat.of K))
variable [IsAffineHom (fieldNormalizationMap X L)]

private abbrev p := fieldNormalizationMap X L
private abbrev N := fieldNormalization X L
private abbrev A (U : X.Opens) := (normalizationSectionsOverBase K X L f).obj (op U)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9100000 in
set_option backward.isDefEq.respectTransparency false in
/-- A regular differential basis on an affine normalization chart
extends to the preimage of each basic open in that base chart. -/
def normalizationCotangentBasis_basicOpen {I : Type*} (U : X.Opens) (hU : IsAffineOpen U)
    (b : Basis I (A K X L f U) Ω[A K X L f U⁄K]) (r : Γ(X, U)) :
    Basis I (A K X L f (X.basicOpen r)) Ω[A K X L f (X.basicOpen r)⁄K] := by
  let V := (p X L) ⁻¹ᵁ U
  let W := X.basicOpen r
  let W' := (p X L) ⁻¹ᵁ W
  let h : W ≤ U := X.basicOpen_le r
  let k : W' ≤ V := (p X L).preimage_mono h
  let q := ((normalizationSectionsOverBase K X L f).map (homOfLE h).op).hom
  let A₀ := A K X L f U
  let B := A K X L f W
  letI : Algebra A₀ B := q.toRingHom.toAlgebra
  letI : IsScalarTower K A₀ B := IsScalarTower.of_algebraMap_eq (fun a => (q.commutes a).symm)
  let s : A₀ := (p X L).app U r
  have hV : IsAffineOpen V := hU.preimage (p X L)
  have hW' : W' = (N X L).basicOpen s := (p X L).preimage_basicOpen r
  have hLoc := hV.isLocalization_of_eq_basicOpen (show Γ(N X L, V) from s) (homOfLE k) hW'
  letI : IsLocalization.Away s B := hLoc
  exact localizationCotangentBasis K A₀ B (Submonoid.powers s) b

/-- A sufficiently small affine open around a point in an overlap
retains the original affine normalization cotangent basis. -/
theorem normalizationCotangentBasis_refine_open {I : Type*} (U V : X.Opens) (hU : IsAffineOpen U)
    (b : Basis I (A K X L f U) Ω[A K X L f U⁄K]) (x : X) (hxU : x ∈ U) (hxV : x ∈ V) :
    ∃ W : X.Opens, x ∈ W ∧ W ≤ U ∧ W ≤ V ∧ IsAffineOpen W ∧
      Nonempty (Basis I (A K X L f W) Ω[A K X L f W⁄K]) := by
  obtain ⟨r, hrV, hxr⟩ := hU.exists_basicOpen_le (⟨x, hxV⟩ : V) hxU
  exact ⟨X.basicOpen r, hxr, X.basicOpen_le r, hrV, hU.basicOpen r,
    ⟨normalizationCotangentBasis_basicOpen K X L f U hU b r⟩⟩

end

end Uniruledness.AbelianCover
