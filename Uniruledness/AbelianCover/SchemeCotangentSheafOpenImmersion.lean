import Uniruledness.AbelianCover.SchemeCotangentDerivationImmersionEquiv
import Mathlib.CategoryTheory.Yoneda

/-!
# Relative cotangent sheaves restrict along open immersions
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite PresheafOfModulesOfCommRing

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X Y : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of K)) (j : Y ⟶ X) [IsOpenImmersion j]

set_option maxHeartbeats 5900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The cotangent sheaf universal property is natural in the target module. -/
theorem schemeCotangentSheafHomEquivDerivation_natural {M N : X.Modules}
    (g : schemeRelativeCotangentSheaf K f ⟶ M) (p : M ⟶ N) :
    schemeCotangentSheafHomEquivDerivation K f N (g ≫ p) =
      schemeCotangentDerivationPostcomp K f p
        (schemeCotangentSheafHomEquivDerivation K f M g) := by
  let S := X.ringCatSheaf
  let J := PresheafOfModules.sheafificationAdjunction (R := S) (𝟙 S.obj)
  let P := schemeRelativeCotangentPresheaf K f
  have h := J.homEquiv_naturality_right (X := P) g p
  ext1
  funext W
  apply AddMonoidHom.ext
  intro x
  change ((schemeRelativeCotangentDerivation K f).postcomp (J.homEquiv P N (g ≫ p))).d x =
    p.app W.unop (((schemeRelativeCotangentDerivation K f).postcomp (J.homEquiv P M g)).d x)
  rw [h] <;> rfl

set_option maxHeartbeats 5700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem schemeCotangentDerivationPushforward_natural {M N : Y.Modules}
    (d : SchemeCotangentSheafDerivation K (j ≫ f) M) (p : M ⟶ N) :
    schemeCotangentDerivationPushforward K f j N (schemeCotangentDerivationPostcomp K (j ≫ f) p d) =
      schemeCotangentDerivationPostcomp K f ((Scheme.Modules.pushforward j).map p)
        (schemeCotangentDerivationPushforward K f j M d) := by
  ext1
  funext W
  apply AddMonoidHom.ext
  intro x
  rfl

private abbrev C := schemeRelativeCotangentSheaf K f
private abbrev G := schemeRelativeCotangentSheaf K (j ≫ f)

set_option maxHeartbeats 5500000 in
set_option backward.isDefEq.respectTransparency false in
private def restrictedCotangentSheafHomEquiv (M : Y.Modules) :
    (G K f j ⟶ M) ≃ ((C K f).restrict j ⟶ M) :=
  (schemeCotangentSheafHomEquivDerivation K (j ≫ f) M).trans
    ((schemeCotangentDerivationOpenImmersionEquiv K f j M).trans
      ((schemeCotangentSheafHomEquivDerivation K f ((Scheme.Modules.pushforward j).obj M)).symm.trans
        ((Scheme.Modules.restrictAdjunction j).homEquiv (C K f) M).symm))

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem restrictedCotangentSheafHomEquiv_natural {M N : Y.Modules}
    (g : G K f j ⟶ M) (p : M ⟶ N) :
    restrictedCotangentSheafHomEquiv K f j N (g ≫ p) =
      restrictedCotangentSheafHomEquiv K f j M g ≫ p := by
  let J := Scheme.Modules.restrictAdjunction j
  let C₀ := C K f
  let d := schemeCotangentSheafHomEquivDerivation K (j ≫ f) M g
  let eM := schemeCotangentSheafHomEquivDerivation K f ((Scheme.Modules.pushforward j).obj M)
  let eN := schemeCotangentSheafHomEquivDerivation K f ((Scheme.Modules.pushforward j).obj N)
  let p' := (Scheme.Modules.pushforward j).map p
  apply (J.homEquiv C₀ N).injective
  rw [J.homEquiv_naturality_right]
  apply eN.injective
  have h₀ (M' : Y.Modules) (g' : G K f j ⟶ M') :
      (J.homEquiv C₀ M') (restrictedCotangentSheafHomEquiv K f j M' g') =
      (schemeCotangentSheafHomEquivDerivation K f ((Scheme.Modules.pushforward j).obj M')).symm
        (schemeCotangentDerivationPushforward K f j M'
          (schemeCotangentSheafHomEquivDerivation K (j ≫ f) M' g')) := by
    unfold restrictedCotangentSheafHomEquiv
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply] <;> rfl
  rw [h₀, h₀]
  change eN (eN.symm (schemeCotangentDerivationPushforward K f j N
    (schemeCotangentSheafHomEquivDerivation K (j ≫ f) N (g ≫ p)))) =
      eN (eM.symm (schemeCotangentDerivationPushforward K f j M d) ≫ p')
  rw [Equiv.apply_symm_apply]
  change _ = schemeCotangentSheafHomEquivDerivation K f _ (_ ≫ p')
  rw [schemeCotangentSheafHomEquivDerivation_natural K f,
    show eM (eM.symm (schemeCotangentDerivationPushforward K f j M d)) =
      schemeCotangentDerivationPushforward K f j M d from Equiv.apply_symm_apply eM _,
    schemeCotangentSheafHomEquivDerivation_natural K (j ≫ f)]
  exact schemeCotangentDerivationPushforward_natural K f j d p

set_option maxHeartbeats 7300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the relative cotangent sheaf along an open immersion
is the relative cotangent sheaf of the restricted structural morphism. -/
def schemeRelativeCotangentSheafRestrictIso :
    (schemeRelativeCotangentSheaf K f).restrict j ≅ schemeRelativeCotangentSheaf K (j ≫ f) := by
  let E : coyoneda.obj (op (G K f j)) ≅ coyoneda.obj (op ((C K f).restrict j)) :=
    NatIso.ofComponents (fun M => (restrictedCotangentSheafHomEquiv K f j M).toIso)
      (fun p => by
        ext g
        exact restrictedCotangentSheafHomEquiv_natural K f j g p)
  exact (coyoneda.fullyFaithful.preimageIso E).unop

end

end Uniruledness.AbelianCover
