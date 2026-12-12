import Mathlib.Topology.Covering.Basic
import Uniruledness.AbelianCover.AnalyticUnramifiedCubicProjection
import Uniruledness.AbelianCover.NormalizationComplexCubicTopology
import Uniruledness.AbelianCover.ToricComplexBranchComplement

/-!
# The topological covering away from the branch divisors
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a transverse cubic chart, being outside the branch locus means
that each of the three normalized roots is nonzero. -/
theorem ExplicitBranchTransverseChart.complexPolynomialSolution_avoids_branches_iff
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i) (t : C.complexPolynomialSolutions) :
    (∀ b, MvPolynomial.aeval t.val.1 (hBranchPolynomialSection ℂ i b) ≠ 0) ↔
      ∀ j, t.val.2 j ≠ 0 := by
  let f (b : Fin 4) := MvPolynomial.aeval t.val.1 (hBranchPolynomialSection ℂ i b)
  have hd : f (C.perm 3) ≠ 0 := t.property.2.1
  have hEq (j : Fin 3) : t.val.2 j ^ 3 * f (C.perm 3) = f (C.perm j.castSucc) :=
    (eq_div_iff hd).mp (t.property.2.2 j)
  constructor
  · intro h j hj
    apply h (C.perm j.castSucc)
    simpa only [hj, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_mul] using (hEq j).symm
  · intro h b hb
    have hb' : b ≠ C.perm 3 := fun e => hd (e ▸ hb)
    have hIndex : C.perm.symm b ≠ Fin.last 3 := by
      intro e
      exact hb' ((C.perm.apply_symm_apply b).symm.trans (congrArg C.perm e))
    obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hIndex
    have hJ : C.perm j.castSucc = b := (congrArg C.perm hj).trans (C.perm.apply_symm_apply b)
    have hProduct : t.val.2 j ^ 3 * f (C.perm 3) = 0 := by
      rw [hEq j, hJ]
      exact hb
    exact (pow_ne_zero 3 (h j)) ((mul_eq_zero.mp hProduct).resolve_right hd)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The affine base projection remains a holomorphic coordinate after
restricting the unramified cubic solutions to the transverse chart domain. -/
theorem ExplicitBranchTransverseChart.complexPolynomialSolutions_has_analyticProjectionChart
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i) (t : C.complexPolynomialSolutions)
    (hRoot : ∀ j, t.val.2 j ≠ 0) :
    ∃ e : OpenPartialHomeomorph C.complexPolynomialSolutions V,
      t ∈ e.source ∧ (e : C.complexPolynomialSolutions → V) = (fun q => q.val.1) ∧
      ∀ v ∈ e.target, AnalyticAt ℂ (fun w => (e.symm w).val) v := by
  let d (z : V) := MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (C.perm 3))
  let s (j : Fin 3) (z : V) := MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (C.perm j.castSucc))
  let S := complexCubicSolutionSpace d s
  let U : Set S := {q | q.val.1 ∈ C.complexBaseDomain}
  have hU : IsOpen U := C.isOpen_complexBaseDomain.preimage (continuous_fst.comp continuous_subtype_val)
  let H : C.complexPolynomialSolutions ≃ₜ U := {
    toEquiv :=
      { toFun := fun w => ⟨⟨w.val, w.property.2⟩, w.property.1⟩
        invFun := fun w => ⟨w.val.val, w.property, w.val.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let f : C.complexPolynomialSolutions → S := Subtype.val ∘ H
  have hf : IsOpenEmbedding f := hU.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding
  obtain ⟨g, hg, hProj, hAnalytic⟩ := complexCubicSolutionSpace_projection_has_analyticOpenChart d s (f t)
    (complexPolynomialEvaluation_analyticAt _ t.val.1)
    (fun _ => complexPolynomialEvaluation_analyticAt _ t.val.1) hRoot
  letI : Nonempty C.complexPolynomialSolutions := ⟨t⟩
  let F := hf.toOpenPartialHomeomorph f
  refine ⟨F.trans g, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, hf.toOpenPartialHomeomorph_source]
    exact ⟨mem_univ _, hg⟩
  · funext q
    change g (f q) = q.val.1
    exact congrFun hProj (f q)
  · intro v hv
    have hTarget : v ∈ g.target := by
      change v ∈ (F.trans g).target at hv
      rw [OpenPartialHomeomorph.trans_target] at hv
      exact hv.1
    have hNear : (fun w => (g.symm w).val) =ᶠ[𝓝 v] (fun w => ((F.trans g).symm w).val) := by
      filter_upwards [(F.trans g).open_target.eventually_mem hv] with w hw
      rw [OpenPartialHomeomorph.trans_target] at hw
      have hW : g.symm w ∈ F.target := hw.2
      have hEq := F.right_inv hW
      exact (congrArg (Subtype.val : S → V × V) hEq).symm
    exact (hAnalytic v hTarget).congr hNear

/-- The affine base projection remains an open coordinate after restricting
the unramified cubic solutions to the transverse chart domain. -/
theorem ExplicitBranchTransverseChart.complexPolynomialSolutions_has_projectionChart
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i) (t : C.complexPolynomialSolutions)
    (hRoot : ∀ j, t.val.2 j ≠ 0) :
    ∃ e : OpenPartialHomeomorph C.complexPolynomialSolutions V,
      t ∈ e.source ∧ (e : C.complexPolynomialSolutions → V) = fun q => q.val.1 := by
  obtain ⟨e, ht, he, _⟩ := C.complexPolynomialSolutions_has_analyticProjectionChart t hRoot
  exact ⟨e, ht, he⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalization projection is a local homeomorphism over the
ordinary complex complement of the four branch divisors. -/
theorem normalizationComplexProjection_isLocalHomeomorphOn_branchComplement :
    IsLocalHomeomorphOn normalizationComplexProjection
      (normalizationComplexProjection ⁻¹' toricComplexBranchComplement) := by
  refine IsLocalHomeomorphOn.mk _ _ ?_
  intro q hq
  obtain ⟨i, C, a, E, t, ha, hE, rfl, hProj, hA⟩ := normalizationComplexPoint_has_cubicChart q
  have hAvoid : a t.val.1 ∈ toricComplexBranchComplement := by
    change normalizationComplexProjection (E t) ∈ toricComplexBranchComplement at hq
    rwa [hProj] at hq
  have hNZ := (toricComplexBranchComplement_chart i a hA t.val.1).mp hAvoid
  have hRoot := (C.complexPolynomialSolution_avoids_branches_iff t).mp hNZ
  obtain ⟨e, ht, he⟩ := C.complexPolynomialSolutions_has_projectionChart t hRoot
  letI : Nonempty C.complexPolynomialSolutions := ⟨t⟩
  let A := hE.toOpenPartialHomeomorph E
  let B := ha.toOpenPartialHomeomorph a
  let D := A.symm.trans (e.trans B)
  refine ⟨D, ?_, ?_⟩
  · change E t ∈ (A.symm.trans (e.trans B)).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_, ?_⟩
    · change E t ∈ A.target
      rw [hE.toOpenPartialHomeomorph_target]
      exact mem_range_self t
    · change A.symm (E t) ∈ (e.trans B).source
      rw [hE.toOpenPartialHomeomorph_left_inv E, OpenPartialHomeomorph.trans_source,
        ha.toOpenPartialHomeomorph_source]
      exact ⟨ht, mem_univ _⟩
  · intro y hy
    have hY : y ∈ A.target := hy.1
    have hInv : E (A.symm y) = y := A.right_inv hY
    change normalizationComplexProjection y = a (e (A.symm y))
    rw [congrFun he (A.symm y)]
    exact (congrArg normalizationComplexProjection hInv).symm.trans (hProj _)

/-- The actual normalization is an ordinary topological covering
over the complement of its branch divisors. -/
theorem normalizationComplexProjection_isCoveringMapOn_branchComplement :
    IsCoveringMapOn normalizationComplexProjection toricComplexBranchComplement := by
  letI : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) := complexProjectivization_t2Space ToricHomogeneousIndex
  letI : T2Space (ℙ ℂ (Fin 4 → ℂ)) := complexProjectivization_t2Space (Fin 4)
  exact IsCoveringMapOn.of_isLocalHomeomorphOn normalizationComplexProjection_continuous
    normalizationComplexProjection_isLocalHomeomorphOn_branchComplement

theorem normalizationComplexUnramified_dense :
    Dense (normalizationComplexProjection ⁻¹' toricComplexBranchComplement) :=
  toricComplexBranchComplement_dense.preimage normalizationComplexProjection_isOpenMap

end

end Uniruledness.AbelianCover
