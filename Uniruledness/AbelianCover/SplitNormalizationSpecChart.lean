import Uniruledness.AbelianCover.SplitNormalizationOffBranches
import Uniruledness.AppendixA.AffineChartFunctionField

/-!
# Apply split restriction in coordinates presented as an affine spectrum
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

universe u

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem branchNormalization_splitRestriction_on_specChart
    (A : Type u) [CommRing A] [IsIntegrallyClosed A] (f : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion f] [Nonempty (Spec (CommRingCat.of A))]
    (hU : IsAffineOpen (f ''ᵁ ⊤))
    (s : Fin 4 → A) (hs : ∀ i, IsUnit (s i)) (hThree : IsUnit (3 : A))
    (χ : BranchAlgebra ((affineChartFunctionFieldMap f).hom ∘ s) ≃ₐ[X.functionField] L)
    {K S : Type u} [Field K] [IsAlgClosed K] [CommRing S] [IsNoetherianRing S] [Algebra K S]
    (g : A →+* S) (c : Fin 4 → K) (hc : ∀ i, c i ≠ 0)
    (heq : g ∘ s = algebraMap K S ∘ c) {ζ : K} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ e : pullback (Spec.map (CommRingCat.ofHom (g.comp (affineChartCoordinates f).inv.hom)))
          ((fieldNormalizationMap X L ∣_ (f ''ᵁ ⊤)) ≫ hU.isoSpec.hom) ≅
          (∐ fun _ : ULift.{u} CoverCharacter => Spec (CommRingCat.of S)),
      ∀ i : ULift.{u} CoverCharacter,
        Sigma.ι _ i ≫ e.inv ≫ pullback.fst _ _ = 𝟙 (Spec (CommRingCat.of S)) := by
  let U := f ''ᵁ ⊤
  let _ : Nonempty U := by
    obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of A)) := inferInstance
    exact ⟨⟨f x, ⟨x, trivial, rfl⟩⟩⟩
  let E := (affineChartCoordinates f).commRingCatIsoToRingEquiv
  let _ : IsIntegrallyClosed Γ(X, U) := IsIntegrallyClosed.of_equiv E
  let s' := E ∘ s
  let g' := g.comp E.symm.toRingHom
  have hEq : g' ∘ s' = algebraMap K S ∘ c := by
    funext i
    change g (E.symm (E (s i))) = algebraMap K S (c i)
    rw [E.symm_apply_apply]
    exact congrFun heq i
  have hThree' : IsUnit (3 : Γ(X, U)) := by
    have h : IsUnit (E (3 : A)) := hThree.map E.toRingHom
    simpa only [map_ofNat] using h
  exact branchNormalization_splitRestriction_of_units X L U hU s'
    (fun i => (hs i).map E.toRingHom) hThree' χ g' c hc hEq hζ

end Uniruledness.AbelianCover
