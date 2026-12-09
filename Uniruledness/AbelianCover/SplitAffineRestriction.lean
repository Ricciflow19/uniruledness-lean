import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Pullbacks
import Uniruledness.AbelianCover.BranchAlgebraTensor
import Uniruledness.AbelianCover.ConstantBranchSections

/-!
# Split affine restrictions of the cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits TensorProduct

noncomputable section

universe u

variable {K R S : Type u} [Field K] [IsAlgClosed K] [CommRing R] [CommRing S]
  [IsNoetherianRing S] [Algebra K S]

private def reindexSheets : (CoverCharacter → S) ≃ₐ[S] (ULift.{u} CoverCharacter → S) where
  toFun x i := x i.down
  invFun x i := x (ULift.up i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def branchRestrictionEquiv (f : R →+* S) (s : Fin 4 → R) (c : Fin 4 → K)
    (hc : ∀ i, c i ≠ 0) (heq : f ∘ s = algebraMap K S ∘ c)
    {ζ : K} (hζ : IsPrimitiveRoot ζ 3) :
    letI := f.toAlgebra
    S ⊗[R] BranchAlgebra s ≃ₐ[S] (ULift.{u} CoverCharacter → S) := by
  let _ : Algebra R S := f.toAlgebra
  let e : BranchAlgebra (f ∘ s) ≃ₐ[S] (CoverCharacter → S) := by
    rw [heq]
    exact constantBranchAlgebraEquiv c hc hζ
  exact ((branchAlgebraTensorEquiv f s).trans e).trans reindexSheets

/-- After a base change in which all four branch sections become nonzero constants,
the cover is the coproduct of 27 copies of the new affine base. -/
def branchRestrictionSplitIso (f : R →+* S) (s : Fin 4 → R) (c : Fin 4 → K)
    (hc : ∀ i, c i ≠ 0) (heq : f ∘ s = algebraMap K S ∘ c)
    {ζ : K} (hζ : IsPrimitiveRoot ζ 3) :
    pullback (Spec.map (CommRingCat.ofHom f))
        (Spec.map (CommRingCat.ofHom (algebraMap R (BranchAlgebra s)))) ≅
      (∐ fun _ : ULift.{u} CoverCharacter => Spec (CommRingCat.of S)) := by
  let _ : Algebra R S := f.toAlgebra
  let e := branchRestrictionEquiv f s c hc heq hζ
  exact (pullbackSpecIso R S (BranchAlgebra s)) ≪≫
    Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.symm.op ≪≫
    (asIso (sigmaSpec fun _ : ULift.{u} CoverCharacter => CommRingCat.of S)).symm

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each of the 27 components maps isomorphically to the affine base. -/
theorem branchRestrictionSplitIso_component_comp (f : R →+* S) (s : Fin 4 → R)
    (c : Fin 4 → K) (hc : ∀ i, c i ≠ 0) (heq : f ∘ s = algebraMap K S ∘ c)
    {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (i : ULift.{u} CoverCharacter) :
    Sigma.ι (fun _ : ULift.{u} CoverCharacter => Spec (CommRingCat.of S)) i ≫
      (branchRestrictionSplitIso f s c hc heq hζ).inv ≫ pullback.fst _ _ =
      𝟙 (Spec (CommRingCat.of S)) := by
  let _ : Algebra R S := f.toAlgebra
  let e := branchRestrictionEquiv f s c hc heq hζ
  let r (_ : ULift.{u} CoverCharacter) := CommRingCat.of S
  have hInv : (branchRestrictionSplitIso f s c hc heq hζ).inv =
      sigmaSpec r ≫ (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.symm.op).inv ≫
        (pullbackSpecIso R S (BranchAlgebra s)).inv := by
    unfold branchRestrictionSplitIso
    simp only [e, r, Iso.trans_inv, Iso.symm_inv, asIso_hom, Category.assoc]
  have hComponent : Sigma.ι (fun _ : ULift.{u} CoverCharacter => Spec (CommRingCat.of S)) i ≫
      sigmaSpec r = Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ULift.{u} CoverCharacter => S) i)) :=
    ι_sigmaSpec r i
  have hProjection : (pullbackSpecIso R S (BranchAlgebra s)).inv ≫
      pullback.fst (Spec.map (CommRingCat.ofHom f))
        (Spec.map (CommRingCat.ofHom (algebraMap R (BranchAlgebra s)))) =
      Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[R] BranchAlgebra s))) :=
    pullbackSpecIso_inv_fst' R S (BranchAlgebra s)
  rw [hInv]
  simp only [Category.assoc, reassoc_of% hComponent, hProjection, Functor.mapIso_inv,
    Iso.op_inv, Iso.symm_inv, Scheme.Spec_map]
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext fun x => congrFun (e.commutes x) i

end

end Uniruledness.AbelianCover
