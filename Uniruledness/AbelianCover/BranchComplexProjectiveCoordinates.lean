import Uniruledness.AbelianCover.BranchCubicProjectiveProduct
import Uniruledness.AbelianCover.BranchProjectivePointRelabel
import Uniruledness.AppendixA.ClosedProjectiveComplexPoints
import Uniruledness.AppendixA.ComplexProjectiveAnalyticTransitions
import Uniruledness.AppendixA.ComplexProjectiveDiagonal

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

/-- The representative obtained by setting the denominator radical to one. -/
def branchComplexRadicalVector (π : Equiv.Perm (Fin 4)) (x : Fin 3 → ℂ) : Fin 4 → ℂ :=
  fun j => Fin.lastCases (motive := fun _ => ℂ) 1 x (π.symm j)

@[simp] theorem branchComplexRadicalVector_denominator (π : Equiv.Perm (Fin 4)) (x : Fin 3 → ℂ) :
    branchComplexRadicalVector π x (π 3) = 1 := by
  change Fin.lastCases (motive := fun _ => ℂ) 1 x (π.symm (π (Fin.last 3))) = 1
  rw [π.symm_apply_apply, Fin.lastCases_last]

@[simp] theorem branchComplexRadicalVector_numerator (π : Equiv.Perm (Fin 4)) (x : Fin 3 → ℂ) (j : Fin 3) :
    branchComplexRadicalVector π x (π j.castSucc) = x j := by
  simp [branchComplexRadicalVector, Fin.lastCases_castSucc]

theorem branchComplexRadicalVector_ne_zero (π : Equiv.Perm (Fin 4)) (x : Fin 3 → ℂ) :
    branchComplexRadicalVector π x ≠ 0 := by
  intro h
  have hOne := congrFun h (π 3)
  exact one_ne_zero (by simpa only [branchComplexRadicalVector_denominator, Pi.zero_apply] using hOne)

theorem branchComplexProjectiveChart_eq_mk_radicalVector (π : Equiv.Perm (Fin 4)) (x : Fin 3 → ℂ) :
    branchComplexProjectiveChart π x =
      Projectivization.mk ℂ (branchComplexRadicalVector π x) (branchComplexRadicalVector_ne_zero π x) := by
  let v := complexProjectiveChartVector (π 3) (branchChartHomeomorph π x)
  have hv : v = branchComplexRadicalVector π x := by
    funext k
    by_cases hk : k = π 3
    · subst k
      simp [v, complexProjectiveChartVector]
    · let j := (branchChartIndex π).symm ⟨k, hk⟩
      have hj : π j.castSucc = k := congrArg Subtype.val ((branchChartIndex π).apply_symm_apply ⟨k, hk⟩)
      change complexProjectiveChartVector (π 3) (branchChartHomeomorph π x) k = _
      rw [← hj, branchComplexRadicalVector_numerator]
      have hne : π j.castSucc ≠ π 3 := (branchChartIndex π j).property
      rw [complexProjectiveChartVector, dif_neg hne]
      change x ((branchChartIndex π).symm (branchChartIndex π j)) = x j
      rw [(branchChartIndex π).symm_apply_apply]
  change Projectivization.mk ℂ v _ = _
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by rw [one_smul, hv]⟩

theorem branchComplexProjectiveChart_isOpenEmbedding (π : Equiv.Perm (Fin 4)) :
    IsOpenEmbedding (branchComplexProjectiveChart π) :=
  (complexProjectiveCoordinateMap_isOpenEmbedding (π 3)).comp (branchChartHomeomorph π).isOpenEmbedding

/-- Scaling the homogeneous radicals acts on affine roots by the ratio
of the scaling factors at the given root and denominating root. -/
theorem branchComplexProjectiveChart_diagonal (π : Equiv.Perm (Fin 4)) (u : Fin 4 → ℂˣ) (x : Fin 3 → ℂ) :
    complexProjectiveDiagonal u (branchComplexProjectiveChart π x) =
      branchComplexProjectiveChart π (fun j => ((u (π j.castSucc) : ℂ) / (u (π 3) : ℂ)) * x j) := by
  simp only [branchComplexProjectiveChart, complexProjectiveDiagonal_coordinate]
  apply congrArg (complexProjectiveCoordinateMap (π 3))
  funext j
  let k := (branchChartIndex π).symm j
  have hk : π k.castSucc = j.val := congrArg Subtype.val ((branchChartIndex π).apply_symm_apply j)
  change ((u j.val : ℂ) / (u (π 3) : ℂ)) * x k = ((u (π k.castSucc) : ℂ) / (u (π 3) : ℂ)) * x k
  rw [hk]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 9500000 in
/-- Changing the denominator and ordering of the projective branch
coordinates is holomorphic wherever both descriptions represent one point. -/
theorem branchComplexProjectiveChart_has_analytic_transition (π τ : Equiv.Perm (Fin 4)) :
    ∃ R : (Fin 3 → ℂ) → (Fin 3 → ℂ), ∀ x y,
      branchComplexProjectiveChart π x = branchComplexProjectiveChart τ y →
        R x = y ∧ AnalyticAt ℂ R x := by
  let A := branchChartHomeomorph π
  let B := branchChartHomeomorph τ
  let T := complexProjectiveCoordinateTransition (π 3) (τ 3)
  let R (x : Fin 3 → ℂ) := B.symm (T (A x))
  refine ⟨R, fun x y h => ?_⟩
  change complexProjectiveCoordinateMap (π 3) (A x) = complexProjectiveCoordinateMap (τ 3) (B y) at h
  have hn : complexProjectiveChartVector (π 3) (A x) (τ 3) ≠ 0 :=
    (complexProjectiveCoordinateMap_mem_range_iff (π 3) (τ 3) (A x)).mp ⟨B y, h.symm⟩
  have hR : T (A x) = B y := (complexProjectiveCoordinateMap_isOpenEmbedding (τ 3)).injective
    ((complexProjectiveCoordinateMap_change (π 3) (τ 3) (A x) hn).trans h)
  have hA : AnalyticAt ℂ (A : (Fin 3 → ℂ) → _) x := by
    apply AnalyticAt.pi
    intro j
    let L : (Fin 3 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj ((branchChartIndex π).symm j)
    exact L.analyticAt x
  have hB : AnalyticAt ℂ (B.symm : _ → (Fin 3 → ℂ)) (T (A x)) := by
    apply AnalyticAt.pi
    intro j
    let L : ({k : Fin 4 // k ≠ τ 3} → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (branchChartIndex τ j)
    exact L.analyticAt (T (A x))
  have hT : AnalyticAt ℂ T (A x) := complexProjectiveCoordinateTransition_analyticAt (π 3) (τ 3) (A x) hn
  change R x = y ∧ AnalyticAt ℂ R x
  constructor
  · change B.symm (T (A x)) = y
    rw [hR, B.symm_apply_apply]
  · exact AnalyticAt.comp (f := T ∘ A) (g := B.symm) (x := x) hB (hT.comp hA)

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
