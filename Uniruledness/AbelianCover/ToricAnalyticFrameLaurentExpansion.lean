import Uniruledness.AbelianCover.ToricAnalyticFrameLaurentSupport

/-!
# Reconstructing analytic Cartier-frame sections from global weights
-/

namespace Uniruledness.AbelianCover

open Complex Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem toricLaurentMonomial_cancel_character (z : V) (hz : ∀ k, z k ≠ 0)
    (c : Character) :
    toricLaurentMonomial z (toricLaurentExponentEquiv.symm (-c)) *
      toricLaurentMonomial z (toricLaurentExponentEquiv.symm c) = 1 := by
  have h : toricLaurentWeightTranslation c (toricLaurentExponentEquiv.symm (-c)) =
      toricLaurentExponentEquiv.symm 0 := by
    apply toricLaurentExponentEquiv.injective
    change toricLaurentExponentEquiv (toricLaurentExponentEquiv.symm
      (toricLaurentExponentEquiv (toricLaurentExponentEquiv.symm (-c)) + c)) =
        toricLaurentExponentEquiv (toricLaurentExponentEquiv.symm 0)
    simp
  rw [← toricLaurentMonomial_translate c _ z hz, h]
  change z 0 ^ (0 : ℤ) * z 1 ^ (0 : ℤ) * z 2 ^ (0 : ℤ) = 1
  simp

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Normalizing the section of a Laurent family in any local Cartier
frame gives back the same normally convergent series on the common torus. -/
theorem toricAnalyticNormalizeFrame_laurentFrameSection
    (d : InvariantDivisor) (i : MaximalChart) {a : Ray → E}
    (ha : ToricLaurentNormallySummable (a ∘ (toricLaurentChartExponentEquiv 0).symm))
    {z : V} (hz : z ∈ torus) :
    toricAnalyticNormalizeFrame d i (toricAnalyticLaurentFrameSection d i a) z =
      ∑' m : Ray, toricLaurentMonomial z m • a ((toricLaurentChartExponentEquiv 0).symm m) := by
  let O := toricLaurentChartExponentEquiv 0
  let I := toricLaurentChartExponentEquiv i
  let L := toricAnalyticFrameExponent d i
  let e := O.symm.trans L
  let x := toricMonomialMap (toricVertexChangeExponents 0 i) z
  let c := chartCoordinates i (divisorLocalCharacter d i)
  let u := toricLaurentMonomial x (toricLaurentExponentEquiv.symm (-c))
  let v := toricLaurentMonomial x (toricLaurentExponentEquiv.symm c)
  let F (n : Ray) := toricLaurentMonomial x n • a (L.symm n)
  have hz₀ (k : Fin 3) : z k ≠ 0 := hz k (Finset.mem_univ k)
  have hx₀ (k : Fin 3) : x k ≠ 0 := toricVertexMonomialChange_ne_zero 0 i hz₀ k
  have hNorm : Summable (fun n => ‖F n‖) := by
    have h := toricAnalyticFrameCoefficients_normallySummable d i ha
      (fun k => ‖x k‖) (fun k => norm_pos_iff.mpr (hx₀ k))
    simpa only [F, L, Function.comp_apply, norm_smul, toricLaurentMonomial,
      toricLaurentRadiusWeight, norm_mul, Complex.norm_zpow, mul_comm] using h
  have hF : Summable F := hNorm.of_norm
  have huv : u * v = 1 := toricLaurentMonomial_cancel_character x hx₀ c
  change u • (∑' n, F n) = ∑' m : Ray, toricLaurentMonomial z m • a (O.symm m)
  rw [← hF.tsum_const_smul u, ← e.tsum_eq (fun n => u • F n)]
  apply tsum_congr
  intro m
  have hExp : e m = toricLaurentWeightTranslation c (I (O.symm m)) := by
    exact congrArg (fun S : Ray ≃ Ray => S (O.symm m)) (toricAnalyticFrameExponent_eq_chartShift d i)
  have hMonomial : toricLaurentMonomial x (I (O.symm m)) = toricLaurentMonomial z m := by
    have h := toricLaurentMonomial_vertex_change 0 i z hz₀ (O.symm m)
    change toricLaurentMonomial x (I (O.symm m)) = toricLaurentMonomial z (O (O.symm m)) at h
    rwa [O.apply_symm_apply] at h
  have hInv : L.symm (e m) = O.symm m :=
    L.symm_apply_apply (O.symm m)
  change u • (toricLaurentMonomial x (e m) • a (L.symm (e m))) =
    toricLaurentMonomial z m • a (O.symm m)
  rw [hInv, hExp, toricLaurentMonomial_translate c _ x hx₀, hMonomial, smul_smul]
  change (u * (toricLaurentMonomial z m * v)) • _ = _
  rw [mul_left_comm u, huv, mul_one]

end

end Uniruledness.AbelianCover
