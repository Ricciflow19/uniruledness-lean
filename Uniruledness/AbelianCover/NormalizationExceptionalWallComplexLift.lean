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

/-- The ordinary complex points on either affine chart of a toric wall. -/
def toricWallAffineParametrization (w : WallIndex) (e : Fin 2) : C(ℂ, toricComplexPoints) :=
  ⟨fun z => toricComplexVertexMap (wallChart w e) (wallComplexAffineAxis w e z),
    (toricComplexVertexMap_openEmbedding (wallChart w e)).continuous.comp
      (wallComplexAffineAxis w e).continuous⟩

theorem toricWallAffineParametrization_injective (w : WallIndex) (e : Fin 2) :
    Function.Injective (toricWallAffineParametrization w e) := by
  intro z u h
  have hAxis := (toricComplexVertexMap_openEmbedding (wallChart w e)).injective h
  simpa [wallComplexAffineAxis_apply] using congrFun hAxis (wallAxis w e)

/-- The ordinary complex points on either affine chart of the exceptional wall. -/
def exceptionalWallBaseParametrization (e : Fin 2) : C(ℂ, toricComplexPoints) :=
  toricWallAffineParametrization 0 e

theorem exceptionalWallBaseParametrization_injective (e : Fin 2) :
    Function.Injective (exceptionalWallBaseParametrization e) :=
  toricWallAffineParametrization_injective 0 e

private theorem exceptionalWall_branchSection_eval (e : Fin 2) (z : ℂ) (b : Fin 4) :
    MvPolynomial.aeval (wallComplexAffineAxis 0 e z) (hBranchPolynomialSection ℂ (wallChart 0 e) b) = 1 := by
  have hj : chartFacet (wallChart 0 e) 0 = 0 := by fin_cases e <;> decide
  have hAxis : 0 ≠ wallAxis 0 e := by fin_cases e <;> decide
  apply hBranchSection_map_eq_one_on_rayZero b (wallChart 0 e) 0 hj
    (MvPolynomial.aeval (wallComplexAffineAxis 0 e z)).toRingHom
  change MvPolynomial.aeval (wallComplexAffineAxis 0 e z) (MvPolynomial.X 0) = 0
  rw [MvPolynomial.aeval_X, wallComplexAffineAxis_apply, if_neg hAxis]

theorem toricWallAffineParametrization_avoids_branch_of_constant (w : WallIndex)
    (h : ∀ e z b, MvPolynomial.aeval (wallComplexAffineAxis w e z) (hBranchPolynomialSection ℂ (wallChart w e) b) = 1)
    (e : Fin 2) (z : ℂ) : toricWallAffineParametrization w e z ∈ toricComplexBranchComplement := by
  let i := wallChart w e
  change toricComplexVertexMap i (wallComplexAffineAxis w e z) ∈ toricComplexBranchComplement
  apply (toricComplexBranchComplement_chart i (toricComplexVertexMap i)
    (toricComplexVertexMap_schemePoint i) (wallComplexAffineAxis w e z)).mpr
  intro b
  rw [h]
  exact one_ne_zero

theorem exceptionalWallBaseParametrization_avoids_branch (e : Fin 2) (z : ℂ) :
    exceptionalWallBaseParametrization e z ∈ toricComplexBranchComplement :=
  toricWallAffineParametrization_avoids_branch_of_constant 0
    (fun j x b => exceptionalWall_branchSection_eval j x b) e z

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
private theorem constantRadicalWall_point_mem (w : WallIndex)
    (h : ∀ e z b, MvPolynomial.aeval (wallComplexAffineAxis w e z) (hBranchPolynomialSection ℂ (wallChart w e) b) = 1)
    (e : Fin 2) (z : ℂ) :
    ((toricWallAffineParametrization w e z).val, exceptionalWallRadicalPoint) ∈
      projectiveProductComplexPointImage normalizationComplexProjectiveEmbedding := by
  let i := wallChart w e
  let v := wallComplexAffineAxis w e z
  let a := toricComplexVertexMap i
  obtain ⟨C, hC⟩ := toricComplexVertexPoint_exists_transverse_domain i v
  let T : C.complexPolynomialSolutions :=
    ⟨(v, fun _ => 1), hC, by
      change MvPolynomial.aeval (wallComplexAffineAxis w e z)
        (hBranchPolynomialSection ℂ (wallChart w e) (C.perm 3)) ≠ 0
      rw [h]
      exact one_ne_zero, fun j => by
      change (1 : ℂ) ^ 3 = MvPolynomial.aeval (wallComplexAffineAxis w e z)
        (hBranchPolynomialSection ℂ (wallChart w e) (C.perm j.castSucc)) /
          MvPolynomial.aeval (wallComplexAffineAxis w e z) (hBranchPolynomialSection ℂ (wallChart w e) (C.perm 3))
      rw [h, h, one_pow, div_one]⟩
  obtain ⟨E, _, hBase, hRadical, _⟩ := C.complexPolynomialSolutions_has_normalizationChart_with_projective_coordinates
    a (toricComplexVertexMap_openEmbedding i) (toricComplexVertexMap_schemePoint i)
  have hFirst : (E T).val.1 = (toricWallAffineParametrization w e z).val :=
    congrArg (Subtype.val : toricComplexPoints → _) (hBase T)
  have hSecond : (E T).val.2 = exceptionalWallRadicalPoint :=
    (hRadical T).trans (branchComplexProjectiveChart_ones C.perm)
  have hPair : (E T).val = ((toricWallAffineParametrization w e z).val, exceptionalWallRadicalPoint) :=
    Prod.ext hFirst hSecond
  rw [← hPair]
  exact (E T).property

/-- A wall with all branch sections equal to one lifts with a constant projective radical point. -/
def normalizationConstantRadicalWallAffineLift (w : WallIndex)
    (h : ∀ e z b, MvPolynomial.aeval (wallComplexAffineAxis w e z) (hBranchPolynomialSection ℂ (wallChart w e) b) = 1)
    (e : Fin 2) : C(ℂ, normalizationComplexPoints) :=
  ⟨fun z => ⟨((toricWallAffineParametrization w e z).val, exceptionalWallRadicalPoint),
      constantRadicalWall_point_mem w h e z⟩,
    (((continuous_subtype_val.comp (toricWallAffineParametrization w e).continuous).prodMk
      continuous_const).subtype_mk _)⟩

theorem normalizationConstantRadicalWallAffineLift_projection (w : WallIndex)
    (h : ∀ e z b, MvPolynomial.aeval (wallComplexAffineAxis w e z) (hBranchPolynomialSection ℂ (wallChart w e) b) = 1)
    (e : Fin 2) (z : ℂ) :
    normalizationComplexProjection (normalizationConstantRadicalWallAffineLift w h e z) =
      toricWallAffineParametrization w e z :=
  Subtype.ext rfl

/-- A lift of each affine exceptional-wall chart, using the common projective radical point. -/
def normalizationExceptionalWallAffineLift (e : Fin 2) : C(ℂ, normalizationComplexPoints) :=
  normalizationConstantRadicalWallAffineLift 0 (fun j z b => exceptionalWall_branchSection_eval j z b) e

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
