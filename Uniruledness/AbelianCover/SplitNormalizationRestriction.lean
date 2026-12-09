import Uniruledness.AbelianCover.BranchNormalizationChart
import Uniruledness.AbelianCover.SplitAffineRestriction

/-!
# Split restrictions of the geometric normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

universe u

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

set_option backward.isDefEq.respectTransparency false in
/-- On an affine base restriction where the four sections are nonzero constants,
the normalization splits, with each component projecting identically to that base. -/
theorem branchNormalization_splitRestriction (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (s : Fin 4 → Γ(X, U)) [IsIntegrallyClosed (BranchAlgebra s)]
    (χ : BranchAlgebra (algebraMap Γ(X, U) X.functionField ∘ s) ≃ₐ[X.functionField] L)
    {K S : Type u} [Field K] [IsAlgClosed K] [CommRing S] [IsNoetherianRing S] [Algebra K S]
    (f : Γ(X, U) →+* S) (c : Fin 4 → K) (hc : ∀ i, c i ≠ 0)
    (heq : f ∘ s = algebraMap K S ∘ c) {ζ : K} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ e : pullback (Spec.map (CommRingCat.ofHom f))
          ((fieldNormalizationMap X L ∣_ U) ≫ hU.isoSpec.hom) ≅
          (∐ fun _ : ULift.{u} CoverCharacter => Spec (CommRingCat.of S)),
      ∀ i : ULift.{u} CoverCharacter, Sigma.ι _ i ≫ e.inv ≫ pullback.fst _ _ = 𝟙 (Spec (CommRingCat.of S)) := by
  let A := Γ(X, U)
  let j := branchNormalizationChartIso X L U hU s χ
  let F := Spec.map (CommRingCat.ofHom f)
  let p := (fieldNormalizationMap X L ∣_ U) ≫ hU.isoSpec.hom
  let q := Spec.map (CommRingCat.ofHom (algebraMap A (BranchAlgebra s)))
  have hj : j.hom ≫ q = p := branchNormalizationChartIso_comp X L U hU s χ
  have hj' : j.inv ≫ p = q := by rw [← hj, Iso.inv_hom_id_assoc]
  let h₁ : pullback F p ⟶ pullback F q :=
    pullback.lift (pullback.fst F p) (pullback.snd F p ≫ j.hom) (by
      rw [Category.assoc, hj, pullback.condition])
  let h₂ : pullback F q ⟶ pullback F p :=
    pullback.lift (pullback.fst F q) (pullback.snd F q ≫ j.inv) (by
      rw [Category.assoc, hj', pullback.condition])
  let d : pullback F p ≅ pullback F q := {
    hom := h₁
    inv := h₂
    hom_inv_id := by apply pullback.hom_ext <;> simp [h₁, h₂, Category.assoc]
    inv_hom_id := by apply pullback.hom_ext <;> simp [h₁, h₂, Category.assoc] }
  let e := branchRestrictionSplitIso f s c hc heq hζ
  refine ⟨d ≪≫ e, fun i => ?_⟩
  change Sigma.ι _ i ≫ (e.inv ≫ h₂) ≫ pullback.fst F p = _
  rw [Category.assoc, Category.assoc, show h₂ ≫ pullback.fst F p = pullback.fst F q from
    pullback.lift_fst _ _ _]
  exact branchRestrictionSplitIso_component_comp f s c hc heq hζ i

end

end Uniruledness.AbelianCover
