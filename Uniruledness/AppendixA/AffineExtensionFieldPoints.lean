import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Extension-field points of affine schemes
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u

variable (K L A : Type u) [CommRing K] [Field L] [CommRing A] [Algebra K L] [Algebra K A]

set_option backward.isDefEq.respectTransparency false in
/-- Extension-field points of an affine scheme over the ground ring
are its ground-algebra evaluation maps into the extension field. -/
noncomputable def affineExtensionFieldPointEquiv :
    {x : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of A) //
      x ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) =
        Spec.map (CommRingCat.ofHom (algebraMap K L))} ≃ (A →ₐ[K] L) where
  toFun x :=
    { toRingHom := (Spec.preimage x.val).hom
      commutes' := fun c => by
        have h := congrArg Spec.preimage x.property
        rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map] at h
        exact ConcreteCategory.congr_hom h c }
  invFun e := ⟨Spec.map (CommRingCat.ofHom e.toRingHom), by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext e.commutes)⟩
  left_inv x := Subtype.ext (Spec.map_preimage x.val)
  right_inv e := by
    apply AlgHom.ext
    intro a
    exact ConcreteCategory.congr_hom (Spec.preimage_map (CommRingCat.ofHom e.toRingHom)) a

/-- The inverse sends an evaluation map to its morphism on spectra. -/
theorem affineExtensionFieldPointEquiv_symm_val (e : A →ₐ[K] L) :
    ((affineExtensionFieldPointEquiv K L A).symm e).val = Spec.map (CommRingCat.ofHom e.toRingHom) :=
  rfl

end Uniruledness.AppendixA
