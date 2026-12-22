import Uniruledness.AbelianCover.NormalizationExceptionalWallSphere

/-!
# The exceptional wall is a compact embedded sphere
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization OnePoint

noncomputable section

set_option maxRecDepth 3072 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exceptionalWallAffineOrigins_ne :
    exceptionalWallBaseParametrization 0 0 ≠ exceptionalWallBaseParametrization 1 0 := by
  let a : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℂ) (0 : ℂ)).toRingHom)
  let s : Spec (CommRingCat.of ℂ) := ⟨⊥, Ideal.isPrime_bot⟩
  let p : Spec (CommRingCat.of (Polynomial ℂ)) := a s
  have hX : Polynomial.X ∈ p.asIdeal := by
    change (Polynomial.aeval (R := ℂ) (0 : ℂ) Polynomial.X : ℂ) ∈ (⊥ : Ideal ℂ)
    simp
  let g := toricProjectiveEmbedding ℂ
  letI : IsClosedImmersion g := toricProjectiveEmbedding_isClosedImmersion ℂ
  intro h
  have hPoint := congrArg (fun t : toricComplexPoints =>
    complexProjectiveSchemePoint ToricHomogeneousIndex t.val) h
  change complexProjectiveSchemePoint ToricHomogeneousIndex
      (toricComplexVertexMap (wallChart 0 0) (wallComplexAffineAxis 0 0 0)).val =
    complexProjectiveSchemePoint ToricHomogeneousIndex
      (toricComplexVertexMap (wallChart 0 1) (wallComplexAffineAxis 0 1 0)).val at hPoint
  rw [← toricComplexVertexMap_schemePoint, ← toricComplexVertexMap_schemePoint] at hPoint
  change (_ ≫ g) = (_ ≫ g) at hPoint
  have hBase := (cancel_mono g).mp hPoint
  rw [← wallComplexAffineAxis_schemePoint, ← wallComplexAffineAxis_schemePoint] at hBase
  let f := wallCurveInclusion ℂ 0
  letI : IsClosedImmersion f := wallCurveInclusion_isClosedImmersion ℂ 0
  rw [← Category.assoc, ← Category.assoc] at hBase
  change (_ ≫ f) = (_ ≫ f) at hBase
  have hWall := (cancel_mono f).mp hBase
  have hEnds : wallAffineChart ℂ 0 0 p = wallAffineChart ℂ 0 1 p :=
    congrArg (fun k : Spec (CommRingCat.of ℂ) ⟶ wallCurve ℂ 0 => k s) hWall
  let c := (wallCurveChart_affineLine ℂ 0 0).choose
  have hFirst : Limits.pullback.fst (maximalChartInclusion ℂ (wallChart 0 0)) (wallCurveInclusion ℂ 0) =
      c.hom ≫ wallChartMap ℂ 0 0 :=
    (wallCurveChart_affineLine ℂ 0 0).choose_spec
  have hOverlap : wallCurveChartInclusion ℂ 0 0 (c.inv p) ∈ Set.range (wallCurveChartInclusion ℂ 0 1) :=
    ⟨(wallCurveChart_affineLine ℂ 0 1).choose.inv p, hEnds.symm⟩
  have hBasic :=
    (wallCurveChart_affineLine_overlap ℂ 0 (by decide : (0 : Fin 2) ≠ 1) c hFirst (c.inv p)).mp hOverlap
  have hIdent : c.hom (c.inv p) = p :=
    congrArg (fun k : Spec (CommRingCat.of (Polynomial ℂ)) ⟶ Spec (CommRingCat.of (Polynomial ℂ)) =>
      k p) c.inv_hom_id
  rw [hIdent] at hBasic
  exact hBasic hX

private theorem normalizationExceptionalWallSphere_coe_ne_infty (z : ℂ) :
    normalizationExceptionalWallSphere (z : OnePoint ℂ) ≠ normalizationExceptionalWallSphere ∞ := by
  rw [normalizationExceptionalWallSphere_coe, normalizationExceptionalWallSphere_infty]
  intro h
  by_cases hz : z = 0
  · subst z
    have hp := congrArg normalizationComplexProjection h
    rw [normalizationExceptionalWallAffineLift_projection, normalizationExceptionalWallAffineLift_projection] at hp
    exact exceptionalWallAffineOrigins_ne hp
  · rw [normalizationExceptionalWallAffineLift_inv z hz] at h
    exact hz (inv_eq_zero.mp (normalizationExceptionalWallAffineLift_injective 1 h))

/-- The compact parametrization identifies the wall with an embedded sphere. -/
theorem normalizationExceptionalWallSphere_injective :
    Function.Injective normalizationExceptionalWallSphere := by
  intro x y h
  induction x using OnePoint.rec generalizing y with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe y => exact False.elim (normalizationExceptionalWallSphere_coe_ne_infty y h.symm)
  | coe x =>
    induction y using OnePoint.rec with
    | infty => exact False.elim (normalizationExceptionalWallSphere_coe_ne_infty x h)
    | coe y =>
      exact congrArg (fun z : ℂ => (z : OnePoint ℂ))
        (normalizationExceptionalWallAffineLift_injective 0 h)

/-- The embedded exceptional sphere is closed in the normalization. -/
theorem normalizationExceptionalWallSphere_isClosedEmbedding :
    Topology.IsClosedEmbedding normalizationExceptionalWallSphere :=
  by
    letI : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) :=
      complexProjectivization_t2Space ToricHomogeneousIndex
    letI : T2Space (ℙ ℂ (Fin 4 → ℂ)) := complexProjectivization_t2Space (Fin 4)
    exact normalizationExceptionalWallSphere.continuous.isClosedEmbedding normalizationExceptionalWallSphere_injective

end

end Uniruledness.AbelianCover
