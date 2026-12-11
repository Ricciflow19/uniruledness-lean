import Uniruledness.AbelianCover.ClosedProjectiveProductComplexPoints

/-!
# Comparing the product and Segre topologies on complex points
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Set Topology Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private abbrev C := Spec (CommRingCat.of ℂ)
private abbrev p (A : Type) := polynomialProjectiveStructureMap A ℂ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The complex point set of the Segre embedding of a subscheme is
homeomorphic to its point set in the product projective topology. -/
def complexSegrePointImageHomeomorph {Z : Scheme.{0}} (j : Z ⟶ SegreSource ℂ I J)
    (f : SegreSource ℂ I J ⟶ polynomialProjectiveSpace (I × J) ℂ)
    (hGround : f ≫ p (I × J) = pullback.fst (p I) (p J) ≫ p I)
    (hChart : ∀ a b, segreProductChartInclusion ℂ a b ≫ f = segreProjectiveChartMap ℂ a b) :
    projectiveProductComplexPointImage j ≃ₜ projectiveComplexPointImage (I × J) (j ≫ f) := by
  let g (q : projectiveProductComplexPointImage j) : projectiveComplexPointImage (I × J) (j ≫ f) :=
    ⟨complexSegreMap q.val, by
      obtain ⟨x, hx⟩ := q.property
      refine ⟨x, ?_⟩
      rw [← Category.assoc, hx, segreProjective_comp_complexProjectiveProductPoint f hChart]⟩
  have hG : IsEmbedding g := by
    have hVal : IsEmbedding (Subtype.val : projectiveComplexPointImage (I × J) (j ≫ f) → _) :=
      IsEmbedding.subtypeVal
    apply hVal.of_comp_iff.mp
    exact complexSegreMap_isClosedEmbedding.isEmbedding.comp IsEmbedding.subtypeVal
  have hSurj : Function.Surjective g := by
    intro q
    obtain ⟨x, hx⟩ := q.property
    let a := pullback.fst (p I) (p J)
    let b := pullback.snd (p I) (p J)
    have hGround₁ : (x ≫ j ≫ a) ≫ p I = 𝟙 C := by
      calc
        _ = x ≫ (j ≫ f) ≫ p (I × J) := by simp only [Category.assoc, hGround, a]
        _ = _ := by
          rw [← Category.assoc x (j ≫ f), hx]
          exact complexProjectiveSchemePoint_over_ground (I × J) q.val
    have hGround₂ : (x ≫ j ≫ b) ≫ p J = 𝟙 C := by
      calc
        _ = x ≫ j ≫ (b ≫ p J) := by simp only [Category.assoc]
        _ = x ≫ j ≫ (a ≫ p I) := congrArg (fun t : SegreSource ℂ I J ⟶ C => x ≫ j ≫ t)
          (pullback.condition (f := p I) (g := p J)).symm
        _ = _ := by simpa only [Category.assoc] using hGround₁
    let E₁ := complexProjectiveSchemePointsEquiv I
    let E₂ := complexProjectiveSchemePointsEquiv J
    let v := E₁.symm ⟨x ≫ j ≫ a, hGround₁⟩
    let w := E₂.symm ⟨x ≫ j ≫ b, hGround₂⟩
    have hPoint : x ≫ j = complexProjectiveProductPoint (v, w) := by
      apply pullback.hom_ext
      · change (x ≫ j) ≫ a = complexProjectiveProductPoint (v, w) ≫ a
        rw [Category.assoc, complexProjectiveProductPoint, pullback.lift_fst]
        exact (congrArg Subtype.val (E₁.apply_symm_apply ⟨x ≫ j ≫ a, hGround₁⟩)).symm
      · change (x ≫ j) ≫ b = complexProjectiveProductPoint (v, w) ≫ b
        rw [Category.assoc, complexProjectiveProductPoint, pullback.lift_snd]
        exact (congrArg Subtype.val (E₂.apply_symm_apply ⟨x ≫ j ≫ b, hGround₂⟩)).symm
    refine ⟨⟨(v, w), x, hPoint⟩, Subtype.ext ?_⟩
    apply (complexProjectiveSchemePointsEquiv (I × J)).injective
    apply Subtype.ext
    change complexProjectiveSchemePoint (I × J) (complexSegreMap (v, w)) =
      complexProjectiveSchemePoint (I × J) q.val
    rw [← segreProjective_comp_complexProjectiveProductPoint f hChart, ← hPoint, Category.assoc, hx]
  exact (Equiv.ofBijective g ⟨hG.injective, hSurj⟩).toHomeomorphOfIsInducing hG.isInducing

end

end Uniruledness.AbelianCover
