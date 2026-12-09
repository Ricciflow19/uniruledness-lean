import Uniruledness.AbelianCover.NormalizationOffBranches
import Uniruledness.AbelianCover.SplitNormalizationRestriction

/-!
# Split normalization restrictions contained in the unramified locus
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits

universe u

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

set_option backward.isDefEq.respectTransparency false in
/-- A restriction on which each unit branch section becomes a nonzero
constant splits into copies of the restricted base. -/
theorem branchNormalization_splitRestriction_of_units (U : X.Opens) (hU : IsAffineOpen U)
    [Nonempty U] [IsIntegrallyClosed Γ(X, U)] (s : Fin 4 → Γ(X, U))
    (hs : ∀ i, IsUnit (s i)) (hThree : IsUnit (3 : Γ(X, U)))
    (χ : BranchAlgebra (algebraMap Γ(X, U) X.functionField ∘ s) ≃ₐ[X.functionField] L)
    {K S : Type u} [Field K] [IsAlgClosed K] [CommRing S] [IsNoetherianRing S] [Algebra K S]
    (f : Γ(X, U) →+* S) (c : Fin 4 → K) (hc : ∀ i, c i ≠ 0)
    (heq : f ∘ s = algebraMap K S ∘ c) {ζ : K} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ e : pullback (Spec.map (CommRingCat.ofHom f))
          ((fieldNormalizationMap X L ∣_ U) ≫ hU.isoSpec.hom) ≅
          (∐ fun _ : ULift.{u} CoverCharacter => Spec (CommRingCat.of S)),
      ∀ i : ULift.{u} CoverCharacter,
        Sigma.ι _ i ≫ e.inv ≫ pullback.fst _ _ = 𝟙 (Spec (CommRingCat.of S)) := by
  let A := Γ(X, U)
  let _ : IsFractionRing A X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  let _ : IsDomain (BranchAlgebra s) := branchAlgebra_isDomain s χ
  let _ : Algebra.Etale A (BranchAlgebra s) := branchAlgebra_etale_of_units s hs hThree
  let _ : IsIntegrallyClosed (BranchAlgebra s) :=
    etale_domain_isIntegrallyClosed A (BranchAlgebra s)
      (FaithfulSMul.algebraMap_injective A (BranchAlgebra s))
  exact branchNormalization_splitRestriction X L U hU s χ f c hc heq hζ

end Uniruledness.AbelianCover
