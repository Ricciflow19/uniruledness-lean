import Uniruledness.AbelianCover.ExplicitBranchBoundary
import Uniruledness.AbelianCover.NormalizationComplexAffineRadicalRatios
import Uniruledness.AbelianCover.WallComplexAffineCoordinates

/-!
# Affine parameters of a lifted exceptional wall curve
-/

namespace Uniruledness.AbelianCover

open Set Topology Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

/-- The ordinary complex points on either affine chart of the exceptional wall. -/
def exceptionalWallBaseParametrization (e : Fin 2) : C(ℂ, toricComplexPoints) :=
  ⟨fun z => toricComplexVertexMap (wallChart 0 e) (wallComplexAffineAxis 0 e z),
    (toricComplexVertexMap_openEmbedding (wallChart 0 e)).continuous.comp
      (wallComplexAffineAxis 0 e).continuous⟩

theorem exceptionalWallBaseParametrization_injective (e : Fin 2) :
    Function.Injective (exceptionalWallBaseParametrization e) := by
  intro z w h
  have hAxis := (toricComplexVertexMap_openEmbedding (wallChart 0 e)).injective h
  simpa [wallComplexAffineAxis_apply] using congrFun hAxis (wallAxis 0 e)

private theorem exceptionalWall_branchSection_eval (e : Fin 2) (z : ℂ) (b : Fin 4) :
    MvPolynomial.aeval (wallComplexAffineAxis 0 e z) (hBranchPolynomialSection ℂ (wallChart 0 e) b) = 1 := by
  have hj : chartFacet (wallChart 0 e) 0 = 0 := by fin_cases e <;> decide
  have hAxis : 0 ≠ wallAxis 0 e := by fin_cases e <;> decide
  apply hBranchSection_map_eq_one_on_rayZero b (wallChart 0 e) 0 hj
    (MvPolynomial.aeval (wallComplexAffineAxis 0 e z)).toRingHom
  change MvPolynomial.aeval (wallComplexAffineAxis 0 e z) (MvPolynomial.X 0) = 0
  rw [MvPolynomial.aeval_X, wallComplexAffineAxis_apply, if_neg hAxis]

theorem exceptionalWallBaseParametrization_avoids_branch (e : Fin 2) (z : ℂ) :
    exceptionalWallBaseParametrization e z ∈ toricComplexBranchComplement := by
  let i := wallChart 0 e
  change toricComplexVertexMap i (wallComplexAffineAxis 0 e z) ∈ toricComplexBranchComplement
  apply (toricComplexBranchComplement_chart i (toricComplexVertexMap i)
    (toricComplexVertexMap_schemePoint i) (wallComplexAffineAxis 0 e z)).mpr
  intro b
  rw [exceptionalWall_branchSection_eval]
  exact one_ne_zero

private def exceptionalWallRadicalPoint : ℙ ℂ (Fin 4 → ℂ) :=
  Projectivization.mk ℂ (fun _ => 1) (by
    intro h
    exact one_ne_zero (congrFun h (0 : Fin 4)))

private theorem branchComplexProjectiveChart_ones (σ : Equiv.Perm (Fin 4)) :
    branchComplexProjectiveChart σ (fun _ => 1) = exceptionalWallRadicalPoint := by
  have hVector : branchComplexRadicalVector σ (fun _ => 1) = fun _ => 1 := by
    funext j
    change Fin.lastCases (motive := fun _ => ℂ) 1 (fun _ => 1) (σ.symm j) = 1
    generalize σ.symm j = k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [Fin.lastCases_last]
    · rw [Fin.lastCases_castSucc]
  simp only [branchComplexProjectiveChart_eq_mk_radicalVector, exceptionalWallRadicalPoint, hVector]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 21000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exceptionalWall_point_mem (e : Fin 2) (z : ℂ) :
    ((exceptionalWallBaseParametrization e z).val, exceptionalWallRadicalPoint) ∈
      projectiveProductComplexPointImage normalizationComplexProjectiveEmbedding := by
  let i := wallChart 0 e
  let v := wallComplexAffineAxis 0 e z
  let a := toricComplexVertexMap i
  obtain ⟨C, hC⟩ := toricComplexVertexPoint_exists_transverse_domain i v
  let T : C.complexPolynomialSolutions :=
    ⟨(v, fun _ => 1), hC, by
      change MvPolynomial.aeval (wallComplexAffineAxis 0 e z)
        (hBranchPolynomialSection ℂ (wallChart 0 e) (C.perm 3)) ≠ 0
      rw [exceptionalWall_branchSection_eval]
      exact one_ne_zero, fun j => by
      change (1 : ℂ) ^ 3 = MvPolynomial.aeval (wallComplexAffineAxis 0 e z)
        (hBranchPolynomialSection ℂ (wallChart 0 e) (C.perm j.castSucc)) /
          MvPolynomial.aeval (wallComplexAffineAxis 0 e z) (hBranchPolynomialSection ℂ (wallChart 0 e) (C.perm 3))
      rw [exceptionalWall_branchSection_eval, exceptionalWall_branchSection_eval, one_pow, div_one]⟩
  obtain ⟨E, _, hBase, hRadical, _⟩ := C.complexPolynomialSolutions_has_normalizationChart_with_projective_coordinates
    a (toricComplexVertexMap_openEmbedding i) (toricComplexVertexMap_schemePoint i)
  have hFirst : (E T).val.1 = (exceptionalWallBaseParametrization e z).val :=
    congrArg (Subtype.val : toricComplexPoints → _) (hBase T)
  have hSecond : (E T).val.2 = exceptionalWallRadicalPoint :=
    (hRadical T).trans (branchComplexProjectiveChart_ones C.perm)
  have hPair : (E T).val = ((exceptionalWallBaseParametrization e z).val, exceptionalWallRadicalPoint) :=
    Prod.ext hFirst hSecond
  rw [← hPair]
  exact (E T).property

/-- A lift of each affine exceptional-wall chart, using the common
projective radical point with all four coordinates equal to one. -/
def normalizationExceptionalWallAffineLift (e : Fin 2) : C(ℂ, normalizationComplexPoints) :=
  ⟨fun z => ⟨((exceptionalWallBaseParametrization e z).val, exceptionalWallRadicalPoint),
      exceptionalWall_point_mem e z⟩,
    (((continuous_subtype_val.comp (exceptionalWallBaseParametrization e).continuous).prodMk
      continuous_const).subtype_mk _)⟩

theorem normalizationExceptionalWallAffineLift_projection (e : Fin 2) (z : ℂ) :
    normalizationComplexProjection (normalizationExceptionalWallAffineLift e z) =
      exceptionalWallBaseParametrization e z :=
  Subtype.ext rfl

theorem normalizationExceptionalWallAffineLift_unramified (e : Fin 2) (z : ℂ) :
    normalizationComplexProjection (normalizationExceptionalWallAffineLift e z) ∈ toricComplexBranchComplement := by
  rw [normalizationExceptionalWallAffineLift_projection]
  exact exceptionalWallBaseParametrization_avoids_branch e z

theorem normalizationExceptionalWallAffineLift_injective (e : Fin 2) :
    Function.Injective (normalizationExceptionalWallAffineLift e) := by
  intro z w h
  apply exceptionalWallBaseParametrization_injective e
  simpa only [normalizationExceptionalWallAffineLift_projection] using congrArg normalizationComplexProjection h

end

end Uniruledness.AbelianCover
