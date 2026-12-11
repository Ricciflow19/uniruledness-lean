import Uniruledness.AbelianCover.AnalyticCubicRoot
import Uniruledness.AbelianCover.NormalizationComplexAffineRadicalRatios
import Uniruledness.AbelianCover.ToricBranchTransverseLine

/-!
# Filling the third power of a transverse branch meridian
-/

namespace Uniruledness.AbelianCover

open Set Filter Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private def transverseCoordinates (w : ℂ) : V := ![0, 1, w]

private theorem transverseCoordinates_continuous : Continuous transverseCoordinates := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact continuous_id

set_option maxRecDepth 4096 in
set_option maxHeartbeats 41000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over a small disk about the chosen transverse branch point, a
parametrized disk in the actual normalization projects by the third power. -/
theorem normalizationTransverseBranchDisk_exists (b : Fin 4) :
    ∃ r > 0, ∃ F : C(Metric.ball (0 : ℂ) r, normalizationComplexPoints),
      ∀ u, normalizationComplexProjection (F u) =
        toricComplexVertexMap 2 ![0, 1, -toricBranchLineOffsets b + u.val ^ 3] := by
  classical
  let w₀ := -toricBranchLineOffsets b
  obtain ⟨C, hC⟩ := toricComplexVertexPoint_exists_transverse_domain 2 (transverseCoordinates w₀)
  let z (u : ℂ) : ℂ := w₀ + u ^ 3
  let D (w : ℂ) : ℂ := w + toricBranchLineOffsets (C.perm 3)
  let H (i : Fin 3) (w : ℂ) : ℂ :=
    (if C.perm i.castSucc = b then 1 else w + toricBranchLineOffsets (C.perm i.castSucc)) / D w
  obtain ⟨ev, hEv, _⟩ := (C.complexBaseDomain_iff_existsUnique (transverseCoordinates w₀)).mp hC
  have hD : D w₀ ≠ 0 := by
    have h := C.eval_branchSections ev (C.perm 3)
    rw [hEv, C.denominator_eq] at h
    change ev ↑C.denominator =
      MvPolynomial.aeval (![0, 1, w₀] : V) (hBranchPolynomialSection ℂ 2 (C.perm 3)) at h
    change w₀ + toricBranchLineOffsets (C.perm 3) ≠ 0
    rw [← toricBranchLine_affine_branch_value, ← h]
    exact isUnit_iff_ne_zero.mp (C.denominator.isUnit.map ev)
  have hDAna : AnalyticAt ℂ D w₀ := analyticAt_id.add analyticAt_const
  have hHAna (i : Fin 3) : AnalyticAt ℂ (H i) w₀ := by
    let N (w : ℂ) := if C.perm i.castSucc = b then (1 : ℂ)
      else w + toricBranchLineOffsets (C.perm i.castSucc)
    have hN : AnalyticAt ℂ N w₀ := by
      by_cases hi : C.perm i.castSucc = b
      · have hEq : N = fun _ : ℂ => (1 : ℂ) := funext fun w => if_pos hi
        rw [hEq]
        exact analyticAt_const
      · have hEq : N = fun w : ℂ => w + toricBranchLineOffsets (C.perm i.castSucc) :=
          funext fun w => if_neg hi
        rw [hEq]
        exact analyticAt_id.add analyticAt_const
    exact hN.div hDAna hD
  have hHNZ (i : Fin 3) : H i w₀ ≠ 0 := by
    change (if C.perm i.castSucc = b then 1 else w₀ + toricBranchLineOffsets (C.perm i.castSucc)) / D w₀ ≠ 0
    apply div_ne_zero _ hD
    by_cases hi : C.perm i.castSucc = b
    · simp [hi]
    · rw [if_neg hi]
      intro h
      apply hi
      exact toricBranchLineOffsets_injective (by
        change -toricBranchLineOffsets b + toricBranchLineOffsets (C.perm i.castSucc) = 0 at h
        linear_combination h)
  have hRoots (i : Fin 3) : ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ w₀ ∧ ∀ᶠ w in 𝓝 w₀, ψ w ^ 3 = H i w := by
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (H i w₀) (by decide : 0 < (3 : ℕ))
    have hU : u ≠ 0 := fun h => hHNZ i (by rw [← hu, h]; norm_num)
    obtain ⟨ψ, _, hAna, hCubic, _⟩ := exists_analyticCubicRoot (hHAna i) hU hu
    exact ⟨ψ, hAna, hCubic⟩
  choose ψ hψAna hψCube using hRoots
  have hW : Continuous z := continuous_const.add (continuous_id.pow _)
  have hW₀ : Tendsto z (𝓝 0) (𝓝 w₀) := by
    have hz : z 0 = w₀ := by simp [z]
    exact hz ▸ (hW.continuousAt (x := 0))
  have hBase : ∀ᶠ u in 𝓝 (0 : ℂ), transverseCoordinates (z u) ∈ C.complexBaseDomain :=
    hW₀.eventually (transverseCoordinates_continuous.continuousAt.eventually
      (C.isOpen_complexBaseDomain.eventually_mem hC))
  have hDen : ∀ᶠ u in 𝓝 (0 : ℂ), D (z u) ≠ 0 :=
    hW₀.eventually (hDAna.continuousAt.eventually (isOpen_compl_singleton.eventually_mem hD))
  have hψ : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ i, ContinuousAt (ψ i) (z u) ∧ ψ i (z u) ^ 3 = H i (z u) := by
    rw [Filter.eventually_all]
    intro i
    exact hW₀.eventually ((hψAna i).eventually_continuousAt.and (hψCube i))
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff_ball.mp (hBase.and (hDen.and hψ))
  let B := Metric.ball (0 : ℂ) r
  let radical (u : B) (i : Fin 3) :=
    if C.perm i.castSucc = b then u.val * ψ i (z u.val) else ψ i (z u.val)
  have hEquation (u : B) (i : Fin 3) :
      radical u i ^ 3 =
        MvPolynomial.aeval (transverseCoordinates (z u.val)) (hBranchPolynomialSection ℂ 2 (C.perm i.castSucc)) /
          MvPolynomial.aeval (transverseCoordinates (z u.val)) (hBranchPolynomialSection ℂ 2 (C.perm 3)) := by
    change radical u i ^ 3 =
      MvPolynomial.aeval (![0, 1, z u.val] : V) (hBranchPolynomialSection ℂ 2 (C.perm i.castSucc)) /
        MvPolynomial.aeval (![0, 1, z u.val] : V) (hBranchPolynomialSection ℂ 2 (C.perm 3))
    rw [toricBranchLine_affine_branch_value, toricBranchLine_affine_branch_value]
    have h := (hBall u.val u.property).2.2 i
    change (if C.perm i.castSucc = b then u.val * ψ i (z u.val) else ψ i (z u.val)) ^ 3 = _
    by_cases hi : C.perm i.castSucc = b
    · rw [if_pos hi, mul_pow, h.2]
      simp only [H, if_pos hi, D, mul_one_div]
      rw [hi]
      congr 1
      dsimp [z, w₀]
      ring
    · rw [if_neg hi, h.2]
      simp only [H, if_neg hi, D]
  let T (u : B) : C.complexPolynomialSolutions :=
    ⟨(transverseCoordinates (z u.val), radical u),
      (hBall u.val u.property).1, by
        change MvPolynomial.aeval (![0, 1, z u.val] : V) (hBranchPolynomialSection ℂ 2 (C.perm 3)) ≠ 0
        rw [toricBranchLine_affine_branch_value]
        exact (hBall u.val u.property).2.1, hEquation u⟩
  have hZ : Continuous (fun u : B => z u.val) := hW.comp continuous_subtype_val
  have hRadical (i : Fin 3) : Continuous (fun u : B => radical u i) := by
    have hΨ : Continuous (fun u : B => ψ i (z u.val)) := continuous_iff_continuousAt.mpr fun u => by
      have hAt : ContinuousAt (ψ i) ((fun v : B => z v.val) u) := ((hBall u.val u.property).2.2 i).1
      exact ContinuousAt.comp' (f := fun v : B => z v.val) (g := ψ i)
        hAt (hZ.continuousAt (x := u))
    by_cases hi : C.perm i.castSucc = b
    · have hEq : (fun u : B => radical u i) = (fun u : B => u.val * ψ i (z u.val)) :=
        funext fun u => if_pos hi
      rw [hEq]
      exact continuous_subtype_val.mul hΨ
    · have hEq : (fun u : B => radical u i) = (fun u : B => ψ i (z u.val)) := funext fun u => if_neg hi
      rwa [hEq]
  have hT : Continuous T := by
    unfold T
    apply Continuous.subtype_mk
    exact (transverseCoordinates_continuous.comp hZ).prodMk (continuous_pi hRadical)
  obtain ⟨E, hE, hProj, _⟩ := C.complexPolynomialSolutions_has_normalizationChart
    (toricComplexVertexMap 2) (toricComplexVertexMap_openEmbedding 2) (toricComplexVertexMap_schemePoint 2)
  exact ⟨r, hr, ⟨E ∘ T, hE.continuous.comp hT⟩, fun u => hProj (T u)⟩

end

end Uniruledness.AbelianCover
