import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Ideal membership under the affine-open spectrum coordinates
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable {X : Scheme.{u}} (I : X.IdealSheafData)

private theorem ideal_mem_of_affineOpen_eq {U V : X.affineOpens} (h : V = U)
    (r : Γ(X, U.val)) :
    (X.presheaf.map (homOfLE (congrArg Subtype.val h).le).op) r ∈ I.ideal V ↔ r ∈ I.ideal U := by
  subst V
  change (X.presheaf.map (𝟙 _) r) ∈ I.ideal U ↔ _
  rw [X.presheaf.map_id, ConcreteCategory.id_apply]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback to the affine spectrum attached to an open preserves
membership in the ideal of that open via the Γ–Spec isomorphism. -/
theorem ideal_mem_fromSpec_top {U : X.Opens} (hU : IsAffineOpen U) (r : Γ(X, U)) :
    (Scheme.ΓSpecIso Γ(X, U)).inv r ∈
      (I.comap hU.fromSpec).ideal ⟨⊤, isAffineOpen_top _⟩ ↔ r ∈ I.ideal ⟨U, hU⟩ := by
  let R := Γ(X, U)
  let j := hU.fromSpec
  let W := j ''ᵁ (⊤ : (Spec R).Opens)
  let V : X.affineOpens := ⟨W, (isAffineOpen_top (Spec R)).image_of_isOpenImmersion j⟩
  have hW : W = U := j.image_top_eq_opensRange.trans hU.opensRange_fromSpec
  have hV : V = ⟨U, hU⟩ := Subtype.ext hW
  let res := X.presheaf.map (homOfLE hW.le).op
  have hE : res ≫ (j.appIso ⊤).hom = (Scheme.ΓSpecIso R).inv := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    have hTop : (⊤ : (Spec R).Opens) ≤ j ⁻¹ᵁ U := hU.fromSpec_preimage_self.ge
    change j.appLE U ⊤ hTop = _
    rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    have hId : (eqToHom hU.fromSpec_preimage_self).op ≫ (homOfLE hTop).op = 𝟙 _ :=
      Subsingleton.elim _ _
    rw [hId, (Spec R).presheaf.map_id, Category.comp_id]
  have ha := ConcreteCategory.congr_hom hE r
  change (j.appIso ⊤).hom (res r) = (Scheme.ΓSpecIso R).inv r at ha
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap, ← ha,
    (j.appIso ⊤).hom_inv_id_apply]
  exact ideal_mem_of_affineOpen_eq I hV r

end

end Uniruledness.AbelianCover
