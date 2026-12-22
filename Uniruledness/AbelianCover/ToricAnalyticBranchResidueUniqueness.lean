import Uniruledness.AbelianCover.NormalizationCotangentLocalBranchResidues
import Uniruledness.AbelianCover.ToricAnalyticSimpleBranchDense

/-!
# Uniqueness of analytic branch residues
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev β (i : MaximalChart) (b : Fin 4) := toricAnalyticBranchCoefficient b i

set_option backward.isDefEq.respectTransparency false in
/-- At a point on a branch, its defining polynomial has a nonzero
normal differential. -/
theorem toricAnalyticBranchCoefficient_fderiv_ne_zero (i : MaximalChart) (b : Fin 4) (x : V)
    (hx : β i b x = 0) : fderiv ℂ (β i b) x ≠ 0 := by
  obtain ⟨e, j, hX, _, hInv, hE⟩ := hBranchPolynomialSection_has_analytic_coordinate_at_zero i b x hx
  let y := e x
  have hy : y ∈ e.target := e.map_source hX
  have hxy : e.symm y = x := e.left_inv hX
  have hNear : β i b ∘ e.symm =ᶠ[𝓝 y] (ContinuousLinearMap.proj j : V →L[ℂ] ℂ) := by
    filter_upwards [e.open_target.eventually_mem hy] with z hz
    change β i b (e.symm z) = z j
    exact (hE (e.symm z)).symm.trans (congrArg (fun w : V => w j) (e.right_inv hz))
  have hD := fderiv_comp y (toricAnalyticBranchCoefficient_differentiable b i (e.symm y)) hInv.differentiableAt
  rw [hxy] at hD
  intro hZero
  rw [hNear.fderiv_eq, ContinuousLinearMap.fderiv, hZero, ContinuousLinearMap.zero_comp] at hD
  have hOne := congrArg (fun L : Ω => L (Pi.single j 1)) hD
  simp at hOne

set_option maxHeartbeats 23000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A logarithmic expression equal to zero outside the branch divisors
has zero residue on every branch, including at their intersections. -/
theorem toricAnalyticBranchResidue_zero_of_zero_expression
    (i : MaximalChart) (W : Set V) (hW : IsOpen W) (p : V → Ω) (r : Fin 4 → V → ℂ)
    (hp : ContinuousOn p W) (hr : ∀ b, ContinuousOn (r b) W)
    (hZero : ∀ x ∈ W, (∀ c, β i c x ≠ 0) →
      p x + ∑ c, r c x • toricAnalyticBranchDLog i c x = 0)
    (b : Fin 4) :
    EqOn (r b) 0 (W ∩ {x | β i b x = 0}) := by
  classical
  let T : Finset (Fin 4) := Finset.univ.erase b
  let U := W ∩ ⋂ c ∈ T, {x | β i c x ≠ 0}
  let D := {x | ∀ c, β i c x ≠ 0}
  have hβ (c : Fin 4) (x : V) : AnalyticAt ℂ (β i c) x :=
    complexPolynomial_analyticAt (hBranchPolynomialSection ℂ i c) x
  have hβC (c : Fin 4) : Continuous (β i c) := continuous_iff_continuousAt.mpr fun x => (hβ c x).continuousAt
  have hDC (c : Fin 4) : Continuous (fderiv ℂ (β i c)) :=
    continuous_iff_continuousAt.mpr fun x => (hβ c x).fderiv.continuousAt
  have hU : IsOpen U := hW.inter (isOpen_biInter_finset fun c _ => isOpen_ne_fun (hβC c) continuous_const)
  have hD : Dense D := by
    apply (toricComplexBranchComplement_dense.preimage (toricComplexVertexMap_openEmbedding i).isOpenMap).mono
    intro x hx c
    exact (toricComplexBranchComplement_chart i _ (toricComplexVertexMap_schemePoint i) x).mp hx c
  let F := fun x => β i b x • p x + r b x • fderiv ℂ (β i b) x +
    ∑ c ∈ T, (β i b x * r c x) • toricAnalyticBranchDLog i c x
  have hF : ContinuousOn F U := by
    have hR (c : Fin 4) : ContinuousOn (r c) U := (hr c).mono inter_subset_left
    have hLog (c : Fin 4) (hc : c ∈ T) : ContinuousOn (toricAnalyticBranchDLog i c) U := by
      unfold toricAnalyticBranchDLog
      apply ContinuousOn.fun_smul _ (hDC c).continuousOn
      exact (hβC c).continuousOn.inv₀ (fun x hx => mem_iInter₂.mp hx.2 c hc)
    exact (((hβC b).continuousOn.fun_smul (hp.mono inter_subset_left)).add
      ((hR b).fun_smul (hDC b).continuousOn)).add (continuousOn_finsetSum T fun c hc =>
        ((hβC b).continuousOn.mul (hR c)).fun_smul (hLog c hc))
  have hScale (x : V) (hx : x ∈ U ∩ D) : F x = 0 := by
    have hxW := hx.1.1
    have hxD := hx.2
    apply ContinuousLinearMap.ext
    intro v
    have h := congrArg (fun ω : Ω => β i b x * ω v) (hZero x hxW hxD)
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, zero_apply, mul_zero,
      mul_add, Finset.mul_sum] at h
    have hSum : (∑ c, β i b x * (r c x * toricAnalyticBranchDLog i c x v)) =
        r b x * fderiv ℂ (β i b) x v + ∑ c ∈ T, (β i b x * r c x) * toricAnalyticBranchDLog i c x v := by
      rw [← Finset.add_sum_erase (s := Finset.univ)
        (fun c => β i b x * (r c x * toricAnalyticBranchDLog i c x v)) (Finset.mem_univ b)]
      congr 1
      · simp only [toricAnalyticBranchDLog, smul_apply, smul_eq_mul]
        change β i b x * (r b x * ((β i b x)⁻¹ * fderiv ℂ (β i b) x v)) = _
        field_simp [hxD b]
      · simp only [mul_assoc, T]
    rw [hSum] at h
    simpa only [F, add_apply, sum_apply, smul_apply, smul_eq_mul, zero_apply,
      add_assoc] using h
  have hExt (x : V) (hx : x ∈ U) : F x = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    let Λ : Ω →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ v
    have hEq : EqOn (Λ ∘ F) (fun _ => (0 : ℂ)) (U ∩ D) := fun z hz => by simp [hScale z hz]
    have he := continuousOn_eqOn_of_dense hD hU (Λ.continuous.comp_continuousOn hF) continuousOn_const hEq hx
    exact he
  have hSimple (x : V) (hx : x ∈ W ∩ toricAnalyticSimpleBranch i b) : r b x = 0 := by
    have hxU : x ∈ U := ⟨hx.1, mem_iInter₂.mpr fun c hc => hx.2.2 c (Finset.mem_erase.mp hc).1⟩
    have h := hExt x hxU
    have hx₀ : β i b x = 0 := hx.2.1
    by_contra hR
    apply toricAnalyticBranchCoefficient_fderiv_ne_zero i b x hx₀
    apply ContinuousLinearMap.ext
    intro v
    have hV := congrArg (fun ω : Ω => ω v) h
    have he : r b x * fderiv ℂ (β i b) x v = 0 := by
      simpa only [F, add_apply, sum_apply, smul_apply, smul_eq_mul, hx₀, zero_mul,
        Finset.sum_const_zero, zero_add, add_zero, zero_apply] using hV
    exact (mul_eq_zero.mp he).resolve_left hR

  intro x hx
  have hClosure : x ∈ closure (W ∩ toricAnalyticSimpleBranch i b) := by
    have h := toricAnalyticBranch_mem_closure_simple i b x hx.2
    rw [mem_closure_iff] at h ⊢
    intro S hS hxS
    obtain ⟨y, hy, hB⟩ := h (S ∩ W) (hS.inter hW) ⟨hxS, hx.1⟩
    exact ⟨y, hy.1, hy.2, hB⟩
  change r b x = 0
  have hCont : ContinuousWithinAt (r b) (W ∩ toricAnalyticSimpleBranch i b) x :=
    ((hr b x hx.1).continuousAt (hW.mem_nhds hx.1)).continuousWithinAt
  exact hCont.eq_const_of_mem_closure hClosure (fun y hy => hSimple y hy)

end

end Uniruledness.AbelianCover
