import Uniruledness.AbelianCover.ComplexCubicLiftWinding
import Uniruledness.AbelianCover.NormalizationComplexAffineRadicalRatios
import Uniruledness.AbelianCover.NormalizationComplexMonodromy

/-!
# The endpoint of an affine covering lift from the branch arguments
-/

namespace Uniruledness.AbelianCover

open Set Topology Uniruledness.AppendixA unitInterval
open scoped LinearAlgebra.Projectivization

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev P := ℙ ℂ (Fin 4 → ℂ)
private abbrev a := toricComplexVertexMap

private def radicalAffineChart : OpenPartialHomeomorph V P :=
  (branchComplexProjectiveChart_isOpenEmbedding (Equiv.refl (Fin 4))).toOpenPartialHomeomorph
    (branchComplexProjectiveChart (Equiv.refl (Fin 4)))

theorem branchComplexProjectiveChart_refl_ratios (q : P) (hq : q.rep 3 ≠ 0) :
    branchComplexProjectiveChart (Equiv.refl (Fin 4)) (fun j => q.rep j.castSucc / q.rep 3) = q := by
  let x (j : Fin 3) := q.rep j.castSucc / q.rep 3
  let w := branchComplexRadicalVector (Equiv.refl (Fin 4)) x
  have h : q.rep 3 • w = q.rep := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · change q.rep 3 * branchComplexRadicalVector (Equiv.refl (Fin 4)) x (Fin.last 3) = _
      rw [show Fin.last 3 = (Equiv.refl (Fin 4)) 3 by rfl, branchComplexRadicalVector_denominator, mul_one]
      rfl
    · change q.rep 3 * branchComplexRadicalVector (Equiv.refl (Fin 4)) x k.castSucc = _
      rw [show k.castSucc = (Equiv.refl (Fin 4)) k.castSucc by rfl, branchComplexRadicalVector_numerator]
      change q.rep 3 * (q.rep k.castSucc / q.rep 3) = q.rep k.castSucc
      field_simp [hq] <;> ring
  rw [branchComplexProjectiveChart_eq_mk_radicalVector]
  exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨q.rep 3, h⟩).symm.trans (Projectivization.mk_rep q)

private theorem radicalAffineChart_mem_target (q : P) (hq : q.rep 3 ≠ 0) : q ∈ radicalAffineChart.target := by
  rw [radicalAffineChart, IsOpenEmbedding.toOpenPartialHomeomorph_target]
  exact ⟨_, branchComplexProjectiveChart_refl_ratios q hq⟩

private theorem radicalAffineChart_symm_apply (q : P) (hq : q.rep 3 ≠ 0) (j : Fin 3) :
    radicalAffineChart.symm q j = q.rep j.castSucc / q.rep 3 := by
  have h := branchComplexProjectiveChart_refl_ratios q hq
  let w (k : Fin 3) := q.rep k.castSucc / q.rep 3
  change radicalAffineChart w = q at h
  have hSource : w ∈ radicalAffineChart.source := by simp [radicalAffineChart]
  exact (congrArg (fun p : P => radicalAffineChart.symm p j) h).symm.trans
    (congrFun (radicalAffineChart.left_inv hSource) j)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 21000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Along a lifted path over an affine vertex chart, each normalized
radical is a continuous cube root of the corresponding branch ratio. -/
theorem normalizationComplexAffineLift_has_continuous_radical
    (i : MaximalChart) {x y : NormalizationUnramifiedComplexPoints} (p : Path x y) (z : C(I, V))
    (hz : ∀ t, normalizationComplexProjection (p t).val = a i (z t)) (j : Fin 3) :
    ∃ u : C(I, ℂ), ∀ t,
      u t = (p t).val.val.2.rep j.castSucc / (p t).val.val.2.rep 3 ∧
      u t ^ 3 = MvPolynomial.aeval (z t) (hBranchPolynomialSection ℂ i j.castSucc) /
        MvPolynomial.aeval (z t) (hBranchPolynomialSection ℂ i 3) := by
  have hNZ (t : I) (k : Fin 4) : MvPolynomial.aeval (z t) (hBranchPolynomialSection ℂ i k) ≠ 0 := by
    have hD : a i (z t) ∈ toricComplexBranchComplement := by rw [← hz t]; exact (p t).property
    exact (toricComplexBranchComplement_chart i (a i) (toricComplexVertexMap_schemePoint i) (z t)).mp hD k
  have hRep (t : I) : (p t).val.val.2.rep 3 ≠ 0 :=
    (normalizationComplexAffineRadicalRep_cube_cross i (z t) (p t).val (hz t) (hNZ t)).1 3
  let R : I → P := fun t => (p t).val.val.2
  have hR : Continuous R := continuous_snd.comp (continuous_subtype_val.comp
    (continuous_subtype_val.comp p.continuous))
  let u : C(I, ℂ) := ⟨fun t => radicalAffineChart.symm (R t) j,
    (continuous_apply j).comp (radicalAffineChart.symm.continuousOn.comp_continuous hR
      (fun t => radicalAffineChart_mem_target (R t) (hRep t)))⟩
  refine ⟨u, fun t => ⟨radicalAffineChart_symm_apply (R t) (hRep t) j, ?_⟩⟩
  change (radicalAffineChart.symm (R t) j) ^ 3 = _
  rw [radicalAffineChart_symm_apply (R t) (hRep t) j]
  exact normalizationComplexAffineRadicalRep_cube_ratio i (z t) (p t).val (hz t) (hNZ t) j.castSucc 3

set_option maxHeartbeats 15000000 in
/-- The endpoint ratio of an actual covering lift is determined by
the argument increment of the corresponding branch ratio. -/
theorem normalizationComplexAffineLift_radical_endpoint_of_angle
    (i : MaximalChart) {x y : NormalizationUnramifiedComplexPoints} (p : Path x y) (z : C(I, V))
    (hz : ∀ t, normalizationComplexProjection (p t).val = a i (z t)) (hLoop : z 1 = z 0)
    (j : Fin 3) (F : C(I, ℝ))
    (hAngle : ∀ t,
      let w := MvPolynomial.aeval (z t) (hBranchPolynomialSection ℂ i j.castSucc) /
        MvPolynomial.aeval (z t) (hBranchPolynomialSection ℂ i 3)
      Complex.exp ((F t : ℂ) * Complex.I) = w / (‖w‖ : ℂ)) :
    y.val.val.2.rep j.castSucc / y.val.val.2.rep 3 =
      (x.val.val.2.rep j.castSucc / x.val.val.2.rep 3) *
        Complex.exp ((((F 1 - F 0) / 3 : ℝ) : ℂ) * Complex.I) := by
  have hNZ (t : I) (k : Fin 4) : MvPolynomial.aeval (z t) (hBranchPolynomialSection ℂ i k) ≠ 0 := by
    have hD : a i (z t) ∈ toricComplexBranchComplement := by rw [← hz t]; exact (p t).property
    exact (toricComplexBranchComplement_chart i (a i) (toricComplexVertexMap_schemePoint i) (z t)).mp hD k
  let w : C(I, ℂ) := ⟨fun t => MvPolynomial.aeval (z t) (hBranchPolynomialSection ℂ i j.castSucc) /
      MvPolynomial.aeval (z t) (hBranchPolynomialSection ℂ i 3),
    ((complexPolynomialEvaluation_continuous _).comp z.continuous).div
      ((complexPolynomialEvaluation_continuous _).comp z.continuous) (fun t => hNZ t 3)⟩
  have hw : w 1 = w 0 := congrArg (fun v : V =>
    MvPolynomial.aeval v (hBranchPolynomialSection ℂ i j.castSucc) /
      MvPolynomial.aeval v (hBranchPolynomialSection ℂ i 3)) hLoop
  obtain ⟨u, hu⟩ := normalizationComplexAffineLift_has_continuous_radical i p z hz j
  have h := complexCubicLift_endpoint_eq_of_angle F hw (fun t => div_ne_zero (hNZ t j.castSucc) (hNZ t 3))
    (fun t => (hu t).2) hAngle
  rw [(hu 1).1, (hu 0).1, p.target, p.source] at h
  exact h

end

end Uniruledness.AbelianCover
