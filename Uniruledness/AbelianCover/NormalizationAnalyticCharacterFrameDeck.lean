import Uniruledness.AbelianCover.NormalizationAnalyticCharacterFrames
import Uniruledness.AbelianCover.ToricComplexBranchComplement

/-!
# Deck covariance and nonvanishing of the analytic character frames
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

private theorem deckMultiplier_cube (g : NormalizationComplexDeckGroup) (j : Fin 4) :
    (homogeneousMultiplier g j : ℂ) ^ 3 = 1 := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change (homogeneousMultiplier g (Fin.last 3) : ℂ) ^ 3 = 1
    simp only [homogeneousMultiplier, Fin.lastCases_last, Units.val_one, one_pow]
  · simpa only [homogeneousMultiplier, Fin.lastCases_castSucc] using
      (mem_rootsOfUnity' 3 (g k).val).mp (g k).property

private theorem deckMultiplier_product {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (a g : CoverCharacter) :
    (∏ b, (homogeneousMultiplier (fun j => (complexCubeRootParameterOfPrimitive hξ (g j)).toMul) b : ℂ) ^
      branchResidue a b) = cubicDeckWeight ξ a g := by
  rw [Fin.prod_univ_castSucc]
  simp only [homogeneousMultiplier, Fin.lastCases_last, Fin.lastCases_castSucc, Units.val_one,
    one_pow, mul_one, complexCubeRootParameterOfPrimitive_value]
  have hRes (j : Fin 3) : branchResidue a j.castSucc = (a j).val := by
    unfold branchResidue
    rw [branchValue_castSucc]
  simp_rw [hRes, ← pow_mul, Finset.prod_pow_eq_pow_sum, cubicDeckWeight]
  apply pow_eq_pow_of_modEq _ hξ.pow_eq_one
  apply (ZMod.natCast_eq_natCast_iff _ _ 3).mp
  simp only [Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  exact Finset.sum_congr rfl (fun j _ => mul_comm (g j) (a j))

set_option maxHeartbeats 6400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The vertex frame function transforms by its specified character
under the actual diagonal action on projective radicals. -/
theorem normalizationVertexCharacterFrameValue_eigen {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (i : MaximalChart) (z : V) (q : Z)
    (hq : normalizationComplexProjection q = toricComplexVertexMap i z) (a g : CoverCharacter) :
    let σ := (normalizationComplexDeckCharacterEquiv (complexCubeRootParameterOfPrimitive hξ)).symm g
    let hσ := (normalizationComplexDeck_proj σ.toMul q).trans hq
    normalizationVertexCharacterFrameValue i z (σ.toMul • q) hσ a =
      cubicDeckWeight ξ a g * normalizationVertexCharacterFrameValue i z q hq a := by
  let σ := ((normalizationComplexDeckCharacterEquiv (complexCubeRootParameterOfPrimitive hξ)).symm g).toMul
  let hσ := (normalizationComplexDeck_proj σ q).trans hq
  let D := Classical.choice (normalizationVertexCharacterFrameData_nonempty i z q hq)
  let w (j : Fin 4) := (homogeneousMultiplier σ j : ℂ) * D.roots j
  have hW : w ≠ 0 := by
    intro h
    apply D.roots_ne_zero
    funext j
    exact (mul_eq_zero.mp (congrFun h j)).resolve_left (homogeneousMultiplier σ j).ne_zero
  let E : VertexCharacterFrameData i z (σ • q) := {
    roots := w
    roots_ne_zero := hW
    scale := D.scale
    projective_eq := by
      change Projectivization.mk ℂ w hW = complexProjectiveDiagonal (homogeneousMultiplier σ) q.val.2
      rw [← D.projective_eq, complexProjectiveDiagonal, Projectivization.map_mk]
      rfl
    cubes := fun b => by
      rw [show w b = (homogeneousMultiplier σ b : ℂ) * D.roots b from rfl,
        mul_pow, deckMultiplier_cube, one_mul, D.cubes]
  }
  change normalizationVertexCharacterFrameValue i z (σ • q) hσ a = _
  rw [normalizationVertexCharacterFrameValue_eq i z (σ • q) hσ E,
    normalizationVertexCharacterFrameValue_eq i z q hq D]
  change D.scale ^ characterDegree a * (∏ j, w j ^ branchResidue a j) =
    cubicDeckWeight ξ a g * (D.scale ^ characterDegree a * ∏ j, D.roots j ^ branchResidue a j)
  simp only [w, mul_pow, Finset.prod_mul_distrib]
  rw [show (∏ j, (homogeneousMultiplier σ j : ℂ) ^ branchResidue a j) = cubicDeckWeight ξ a g
    from deckMultiplier_product hξ a g]
  ring

/-- A vertex frame has no zeros above the unramified base. -/
theorem normalizationVertexCharacterFrameValue_ne_zero
    (i : MaximalChart) (z : V) (q : Z) (hq : normalizationComplexProjection q = toricComplexVertexMap i z)
    (hz : toricComplexVertexMap i z ∈ toricComplexBranchComplement) (a : CoverCharacter) :
    normalizationVertexCharacterFrameValue i z q hq a ≠ 0 := by
  let D := Classical.choice (normalizationVertexCharacterFrameData_nonempty i z q hq)
  have hBranch : ∀ b, MvPolynomial.aeval z (hBranchPolynomialSection ℂ i b) ≠ 0 :=
    (toricComplexBranchComplement_chart i (toricComplexVertexMap i) (toricComplexVertexMap_schemePoint i) z).mp hz
  have hD (b : Fin 4) : D.scale * D.roots b ^ 3 ≠ 0 := (D.cubes b).symm ▸ hBranch b
  have hR (b : Fin 4) : D.roots b ≠ 0 := fun h => hD b (by simp [h])
  have hs : D.scale ≠ 0 := fun h => hD 0 (by simp [h])
  rw [normalizationVertexCharacterFrameValue_eq i z q hq D]
  exact mul_ne_zero (pow_ne_zero _ hs) (Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hR j)))

end

end Uniruledness.AbelianCover
