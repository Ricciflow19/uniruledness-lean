import Uniruledness.AbelianCover.BranchCubicProjectiveProduct
import Uniruledness.AbelianCover.BranchProjectivePointRelabel
import Uniruledness.AppendixA.ClosedProjectiveComplexPoints

/-!
# Ordinary projective coordinates for the branch radicals
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Topology Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

private def branchChartIndex (π : Equiv.Perm (Fin 4)) : Fin 3 ≃ {j : Fin 4 // j ≠ π 3} :=
  Equiv.ofBijective (fun j => ⟨π j.castSucc, fun h => (ne_of_lt j.castSucc_lt_last) (π.injective h)⟩) ⟨by
    intro j k h
    have h' := π.injective (congrArg Subtype.val h)
    exact Fin.ext (congrArg (fun j : Fin 4 => j.val) h'), by
    intro j
    have h : π.symm j.val ≠ Fin.last 3 := by
      intro hEq
      apply j.property
      rw [← π.apply_symm_apply j.val, hEq]
      rfl
    obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr h
    refine ⟨k, Subtype.ext ?_⟩
    change π k.castSucc = j.val
    rw [hk, π.apply_symm_apply]⟩

private def branchChartHomeomorph (π : Equiv.Perm (Fin 4)) :
    (Fin 3 → ℂ) ≃ₜ ({j : Fin 4 // j ≠ π 3} → ℂ) where
  toEquiv :=
    { toFun := fun x j => x ((branchChartIndex π).symm j)
      invFun := fun x j => x (branchChartIndex π j)
      left_inv := fun _ => funext (fun _ => by simp)
      right_inv := fun _ => funext (fun _ => by simp) }
  continuous_toFun := continuous_pi (fun _ => continuous_apply _)
  continuous_invFun := continuous_pi (fun _ => continuous_apply _)

/-- The normalized branch projective chart in the order given by the roots. -/
def branchComplexProjectiveChart (π : Equiv.Perm (Fin 4)) (x : Fin 3 → ℂ) : ℙ ℂ (Fin 4 → ℂ) :=
  complexProjectiveCoordinateMap (π 3) (branchChartHomeomorph π x)

theorem branchComplexProjectiveChart_isOpenEmbedding (π : Equiv.Perm (Fin 4)) :
    IsOpenEmbedding (branchComplexProjectiveChart π) :=
  (complexProjectiveCoordinateMap_isOpenEmbedding (π 3)).comp (branchChartHomeomorph π).isOpenEmbedding

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The branch projective chart agrees with affine scheme evaluation. -/
theorem branchComplexProjectiveChart_schemePoint (π : Equiv.Perm (Fin 4)) (x : Fin 3 → ℂ) :
    complexProjectiveSchemePoint (Fin 4) (branchComplexProjectiveChart π x) =
      complexAffinePoint x ≫ branchProjectiveCoordinateAffineInclusion ℂ π := by
  let w := complexProjectiveChartVector (π 3) (branchChartHomeomorph π x)
  have hOne : w (π 3) = 1 := by simp [w, complexProjectiveChartVector]
  have hw : w (π 3) ≠ 0 := hOne.symm ▸ one_ne_zero
  have hW : w ≠ 0 := by intro h; exact hw (congrFun h (π 3))
  have hRatios : (fun j : Fin 3 => w (π j.castSucc) / w (π 3)) = x := by
    funext j
    have hne : π j.castSucc ≠ π 3 := fun h => (ne_of_lt j.castSucc_lt_last) (π.injective h)
    rw [hOne, div_one]
    change complexProjectiveChartVector (π 3) (branchChartHomeomorph π x) (π j.castSucc) = x j
    rw [complexProjectiveChartVector, dif_neg hne]
    exact congrArg x ((branchChartIndex π).symm_apply_apply j)
  change complexProjectiveSchemePoint (Fin 4) (Projectivization.mk ℂ w hW) = _
  rw [complexProjectiveSchemePoint_mk (Fin 4) _ _ hw]
  change branchProjectivePoint ℂ w hw = _
  rw [branchProjectivePoint_eq_coordinateAffine ℂ w π hw hw, hRatios]
  rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a cubic algebra at complex numbers maps to the
projective point with those three roots as its normalized coordinates. -/
theorem branchCubicToProjective_complexEvaluation {R : Type} [CommRing R] [Algebra ℂ R]
    (s : Fin 4 → R) (π : Equiv.Perm (Fin 4))
    (g : BranchCubicQuotient (s ∘ π) →+* ℂ)
    (hg : ∀ a : ℂ, g (algebraMap R (BranchCubicQuotient (s ∘ π)) (algebraMap ℂ R a)) = a) :
    Spec.map (CommRingCat.ofHom g) ≫ branchCubicToProjective ℂ R s π =
      complexProjectiveSchemePoint (Fin 4)
        (branchComplexProjectiveChart π (fun j => g (branchQuotientRoot (s ∘ π) j))) := by
  let B := BranchCubicQuotient (s ∘ π)
  let q := (Ideal.Quotient.mk (Ideal.span (Set.range (branchCubicRelation (s ∘ π))))).comp
    (MvPolynomial.map (algebraMap ℂ R) : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 3) R)
  let x (j : Fin 3) := g (branchQuotientRoot (s ∘ π) j)
  have hEval : g.comp q = (MvPolynomial.aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change g ((Ideal.Quotient.mk _) (MvPolynomial.map (algebraMap ℂ R) (MvPolynomial.C a))) =
        MvPolynomial.aeval x (MvPolynomial.C a)
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]
      exact hg a
    · intro j
      change g ((Ideal.Quotient.mk _) (MvPolynomial.map (algebraMap ℂ R) (MvPolynomial.X j))) =
        MvPolynomial.aeval x (MvPolynomial.X j)
      rw [MvPolynomial.map_X, MvPolynomial.aeval_X]
      rfl
  rw [branchComplexProjectiveChart_schemePoint]
  change Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom q) ≫
    branchProjectiveCoordinateAffineInclusion ℂ π = complexAffinePoint x ≫ _
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hEval]
  rfl

end

end Uniruledness.AbelianCover
