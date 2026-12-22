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

section TensorSplitting

variable {T : Type u} [CommRing T] [Algebra R S] [Algebra R T]
variable {ι : Type u} [Finite ι]

private def tensorSplitIso (e : S ⊗[R] T ≃ₐ[S] (ι → S)) :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))
        (Spec.map (CommRingCat.ofHom (algebraMap R T))) ≅
      (∐ fun _ : ι => Spec (CommRingCat.of S)) :=
  (pullbackSpecIso R S T) ≪≫
    Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.symm.op ≪≫
    (asIso (sigmaSpec fun _ : ι => CommRingCat.of S)).symm

set_option maxHeartbeats 1000000 in
private theorem tensorSplitIso_component_comp (e : S ⊗[R] T ≃ₐ[S] (ι → S)) (i : ι) :
    Sigma.ι (fun _ : ι => Spec (CommRingCat.of S)) i ≫
      (tensorSplitIso e).inv ≫ pullback.fst _ _ = 𝟙 (Spec (CommRingCat.of S)) := by
  unfold tensorSplitIso
  simp only [Iso.trans_inv, Iso.symm_inv, asIso_hom, Category.assoc,
    ι_sigmaSpec_assoc, pullbackSpecIso_inv_fst', Functor.mapIso_inv, Iso.op_inv, Scheme.Spec_map]
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext fun x => congrFun (e.commutes x) i

end TensorSplitting

/-- After a base change in which all four branch sections become nonzero constants,
the cover is the coproduct of 27 copies of the new affine base. -/
def branchRestrictionSplitIso (f : R →+* S) (s : Fin 4 → R) (c : Fin 4 → K)
    (hc : ∀ i, c i ≠ 0) (heq : f ∘ s = algebraMap K S ∘ c)
    {ζ : K} (hζ : IsPrimitiveRoot ζ 3) :
    pullback (Spec.map (CommRingCat.ofHom f))
        (Spec.map (CommRingCat.ofHom (algebraMap R (BranchAlgebra s)))) ≅
      (∐ fun _ : ULift.{u} CoverCharacter => Spec (CommRingCat.of S)) := by
  let _ : Algebra R S := f.toAlgebra
  exact tensorSplitIso (branchRestrictionEquiv f s c hc heq hζ)

/-- Each of the 27 components maps isomorphically to the affine base. -/
theorem branchRestrictionSplitIso_component_comp (f : R →+* S) (s : Fin 4 → R)
    (c : Fin 4 → K) (hc : ∀ i, c i ≠ 0) (heq : f ∘ s = algebraMap K S ∘ c)
    {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (i : ULift.{u} CoverCharacter) :
    Sigma.ι (fun _ : ULift.{u} CoverCharacter => Spec (CommRingCat.of S)) i ≫
      (branchRestrictionSplitIso f s c hc heq hζ).inv ≫ pullback.fst _ _ =
      𝟙 (Spec (CommRingCat.of S)) := by
  let _ : Algebra R S := f.toAlgebra
  exact tensorSplitIso_component_comp (branchRestrictionEquiv f s c hc heq hζ) i

end

end Uniruledness.AbelianCover
