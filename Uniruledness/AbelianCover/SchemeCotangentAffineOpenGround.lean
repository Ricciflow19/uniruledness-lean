import Uniruledness.AbelianCover.AffineCotangentDerivationPrincipalCover
import Uniruledness.AbelianCover.SchemeCotangentAffineGround
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Ground and global section maps of the affine open itself
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

set_option maxHeartbeats 5700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The structural morphism of the spectrum of the ring of an affine
open is the one given by the ground action on that ring. -/
theorem schemeCotangentAffineOpen_fromSpec_comp {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ f = Spec.map (schemeSectionsGroundHom K f U) := by
  let V : (Spec (CommRingCat.of K)).Opens := ⊤
  let hV : IsAffineOpen V := isAffineOpen_top _
  let e : U ≤ f ⁻¹ᵁ V := by simp [V]
  have h := IsAffineOpen.SpecMap_appLE_fromSpec f hV hU e
  change Spec.map (f.appLE V U e) ≫ hV.fromSpec = hU.fromSpec ≫ f at h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h
  rw [← h, ← Spec.map_comp]
  rfl

set_option maxHeartbeats 6800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Under the canonical affine chart, pulling back the functions on the
affine open to the chart's global functions is the usual Γ–Spec map. -/
theorem schemeCotangentAffineOpen_appIso_top {U : X.Opens} (hU : IsAffineOpen U) :
    let j := hU.fromSpec
    let hImg : j ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U :=
      j.image_top_eq_opensRange.trans hU.opensRange_fromSpec
    X.presheaf.map (eqToHom hImg).op ≫ (j.appIso ⊤).hom = (Scheme.ΓSpecIso Γ(X, U)).inv := by
  let j := hU.fromSpec
  let hImg : j ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U :=
    j.image_top_eq_opensRange.trans hU.opensRange_fromSpec
  change X.presheaf.map (eqToHom hImg).op ≫ (j.appIso ⊤).hom = _
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  change j.appLE U ⊤ hU.fromSpec_preimage_self.ge = _
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc,
    ← (Spec Γ(X, U)).presheaf.map_comp]
  have hId : (eqToHom hU.fromSpec_preimage_self).op ≫
      (homOfLE hU.fromSpec_preimage_self.ge).op = 𝟙 _ := Subsingleton.elim _ _
  rw [hId, (Spec Γ(X, U)).presheaf.map_id, Category.comp_id]

end

end Uniruledness.AbelianCover
