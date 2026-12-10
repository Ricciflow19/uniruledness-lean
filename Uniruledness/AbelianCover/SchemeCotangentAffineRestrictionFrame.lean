import Uniruledness.AbelianCover.AffineCotangentSheafComparison
import Uniruledness.AbelianCover.SchemeCotangentAffineOpenGround
import Uniruledness.AbelianCover.SchemeCotangentSheafOpenImmersion

/-!
# A relative cotangent frame on the spectrum of an affine open
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

private def affineCotangentTransportToMorph (A : CommRingCat.{u}) [Algebra K A]
    (g : Spec A ⟶ Spec ↧K) (h : g = affineStructureMorph K A) :
    affineCotangentSheaf K A ≅ schemeRelativeCotangentSheaf K g :=
  (schemeAffineCotangentSheafIso K A).symm ≪≫
    eqToIso (congrArg (schemeRelativeCotangentSheaf K) h.symm)

set_option maxHeartbeats 350000 in
set_option backward.isDefEq.respectTransparency false in
private theorem affineCotangentTransportToMorph_derivative
    (A : CommRingCat.{u}) [Algebra K A] (g : Spec A ⟶ Spec ↧K)
    (h : g = affineStructureMorph K A) (a : A) :
    (affineCotangentTransportToMorph K A g h).hom.app ⊤
        (affineCotangentSheafSectionsEquiv K A (D K A a)) =
      (schemeCotangentSheafUniversalDerivation K g).d ((Scheme.ΓSpecIso A).inv a) := by
  subst g
  change ((schemeAffineCotangentSheafIso K A).inv ≫ 𝟙 _).app ⊤
      (affineCotangentSheafSectionsEquiv K A (D K A a)) = _
  rw [Category.comp_id]
  exact schemeAffineCotangentSheafIso_inv_derivative K A a

set_option backward.isDefEq.respectTransparency false in
/-- The affine cotangent sheaf identifies with the relative cotangent
sheaf restricted to the spectrum of an affine open. -/
def schemeAffineOpenCotangentRestrictionIso {U : X.Opens} (hU : IsAffineOpen U) :
    let A := Γ(X, U)
    letI : Algebra K A := (schemeSectionsGroundHom K f U).hom.toAlgebra
    affineCotangentSheaf K A ≅ (schemeRelativeCotangentSheaf K f).restrict hU.fromSpec := by
  let A := Γ(X, U)
  letI : Algebra K A := (schemeSectionsGroundHom K f U).hom.toAlgebra
  let j := hU.fromSpec
  letI : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  let i := schemeRelativeCotangentSheafRestrictIso K f j
  have h := schemeCotangentAffineOpen_fromSpec_comp K f hU
  exact affineCotangentTransportToMorph K A (j ≫ f) h ≪≫ i.symm

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
theorem schemeAffineOpenCotangentRestrictionIso_derivative {U : X.Opens} (hU : IsAffineOpen U)
    (a : Γ(X, U)) :
    let A := Γ(X, U)
    letI : Algebra K A := (schemeSectionsGroundHom K f U).hom.toAlgebra
    (schemeAffineOpenCotangentRestrictionIso K f hU).hom.app ⊤
        (affineCotangentSheafSectionsEquiv K A (D K A a)) =
      (schemeCotangentSheafUniversalDerivation K f).d
        ((hU.fromSpec.appIso ⊤).inv ((Scheme.ΓSpecIso A).inv a)) := by
  let A := Γ(X, U)
  letI : Algebra K A := (schemeSectionsGroundHom K f U).hom.toAlgebra
  let j := hU.fromSpec
  letI : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  let M := schemeRelativeCotangentSheaf K f
  let i := schemeRelativeCotangentSheafRestrictIso K f j
  let g := affineStructureMorph K A
  have h : j ≫ f = g := schemeCotangentAffineOpen_fromSpec_comp K f hU
  let U₀ : (Spec A).Opens := ⊤
  let E : affineCotangentSheaf K A ≅ M.restrict j := schemeAffineOpenCotangentRestrictionIso K f hU
  let J := affineCotangentTransportToMorph K A (j ≫ f) h
  let b : Γ(Spec A, U₀) := (Scheme.ΓSpecIso A).inv a
  let z : Γ(affineCotangentSheaf K A, U₀) := affineCotangentSheafSectionsEquiv K A (D K A a)
  let y : Γ(M.restrict j, U₀) := (schemeCotangentSheafUniversalDerivation K f).d ((j.appIso U₀).inv b)
  have hTransform :
      J.hom.app U₀ z = (schemeCotangentSheafUniversalDerivation K (j ≫ f)).d b :=
    affineCotangentTransportToMorph_derivative K A (j ≫ f) h a
  have hDer : i.hom.app U₀ y = (schemeCotangentSheafUniversalDerivation K (j ≫ f)).d b :=
    schemeRelativeCotangentSheafRestrictIso_derivative K f j U₀ b
  change E.hom.app U₀ z = y
  calc
    _ = i.inv.app U₀ (J.hom.app U₀ z) := rfl
    _ = i.inv.app U₀ (i.hom.app U₀ y) := congrArg (i.inv.app U₀) (hTransform.trans hDer.symm)
    _ = y := congrArg (fun H : M.restrict j ⟶ M.restrict j => H.app U₀ y) i.hom_inv_id

end

end Uniruledness.AbelianCover
