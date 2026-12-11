import Uniruledness.AbelianCover.NormalizationComplexDeckAction
import Uniruledness.AbelianCover.ToricComplexAnalyticManifold

/-!
# Radical ratios over a prescribed affine vertex chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Topology Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

private abbrev V := Fin 3 → ℂ

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ

local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A transverse domain exists at every point in a prescribed vertex
chart. -/
theorem toricComplexVertexPoint_exists_transverse_domain (i : MaximalChart) (z : V) :
    ∃ C : ExplicitBranchTransverseChart ℂ i, z ∈ C.complexBaseDomain := by
  let x := complexAffineEvaluationPrime z
  obtain ⟨C, hC⟩ := hBranchNormalization_transverse_neighbourhood ℂ i x hBranchComplexCubeRoot_primitive
  letI := C.chartOpenImmersion
  change hBranchPolynomialChart ℂ i x ∈ C.chart ''ᵁ ⊤ at hC
  rw [C.chart.image_top_eq_opensRange] at hC
  obtain ⟨w, hw⟩ := hC
  refine ⟨C, w, ?_⟩
  change (Spec.map C.polyRestriction) w = x
  apply (hBranchPolynomialChart ℂ i).isOpenEmbedding.injective
  change (Spec.map C.polyRestriction ≫ hBranchPolynomialChart ℂ i) w = _
  rw [C.polyRestriction_comp]
  exact hw

set_option maxRecDepth 3072 in
set_option maxHeartbeats 23000000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a point of the normalization over a chosen unramified vertex
chart, the projective radical coordinates are all nonzero and their
cubes satisfy the homogeneous branch equations in that chart. -/
theorem normalizationComplexAffineRadicalRep_cube_cross
    (i : MaximalChart) (z : V) (q : normalizationComplexPoints)
    (hq : normalizationComplexProjection q = toricComplexVertexMap i z)
    (hNZ : ∀ j, MvPolynomial.aeval z (hBranchPolynomialSection ℂ i j) ≠ 0) :
    (∀ j, q.val.2.rep j ≠ 0) ∧ ∀ j k,
      q.val.2.rep j ^ 3 * MvPolynomial.aeval z (hBranchPolynomialSection ℂ i k) =
        q.val.2.rep k ^ 3 * MvPolynomial.aeval z (hBranchPolynomialSection ℂ i j) := by
  let a := toricComplexVertexMap i
  let s (j : Fin 4) := MvPolynomial.aeval z (hBranchPolynomialSection ℂ i j)
  obtain ⟨C, hC⟩ := toricComplexVertexPoint_exists_transverse_domain i z
  let ha := toricComplexVertexMap_openEmbedding i
  obtain ⟨E, _, hBase, hRad, hRange⟩ := C.complexPolynomialSolutions_has_normalizationChart_with_projective_coordinates
    a ha (toricComplexVertexMap_schemePoint i)
  have hIn : q ∈ range E := by rw [hRange]; exact ⟨z, hC, hq.symm⟩
  obtain ⟨t, ht⟩ := hIn
  have hZ : t.val.1 = z := ha.injective ((hBase t).symm.trans
    ((congrArg normalizationComplexProjection ht).trans hq))
  let w := branchComplexRadicalVector C.perm t.val.2
  have hOne (j : Fin 4) : w j ^ 3 * s (C.perm 3) = s j := by
    let k := C.perm.symm j
    have hk : C.perm k = j := C.perm.apply_symm_apply j
    rw [← hk]
    refine Fin.lastCases ?_ (fun l => ?_) k
    · change branchComplexRadicalVector C.perm t.val.2 (C.perm 3) ^ 3 * s (C.perm 3) = _
      simp
    · change branchComplexRadicalVector C.perm t.val.2 (C.perm l.castSucc) ^ 3 * s (C.perm 3) = _
      rw [branchComplexRadicalVector_numerator]
      have h := t.property.2.2 l
      change t.val.2 l ^ 3 = MvPolynomial.aeval t.val.1 (hBranchPolynomialSection ℂ i (C.perm l.castSucc)) /
        MvPolynomial.aeval t.val.1 (hBranchPolynomialSection ℂ i (C.perm 3)) at h
      rw [hZ] at h
      exact (eq_div_iff (hNZ (C.perm 3))).mp h
  have hw (j : Fin 4) : w j ≠ 0 := by
    intro h
    have hs := hOne j
    rw [h, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_mul] at hs
    exact hNZ j hs.symm
  have hCross (j k : Fin 4) : w j ^ 3 * s k = w k ^ 3 * s j := by
    rw [← hOne j, ← hOne k]
    ring
  have hRep : q.val.2 = Projectivization.mk ℂ w (branchComplexRadicalVector_ne_zero C.perm t.val.2) := by
    rw [← ht, hRad, branchComplexProjectiveChart_eq_mk_radicalVector]
  obtain ⟨scale, hScale⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp
    ((Projectivization.mk_rep q.val.2).trans hRep)
  have hScaleNZ : scale ≠ 0 := by
    intro h
    apply q.val.2.rep_ne_zero
    rw [← hScale, h, zero_smul]
  have hAt (j : Fin 4) : scale * w j = q.val.2.rep j := by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hScale j
  constructor
  · intro j
    rw [← hAt j]
    exact mul_ne_zero hScaleNZ (hw j)
  · intro j k
    change q.val.2.rep j ^ 3 * s k = q.val.2.rep k ^ 3 * s j
    rw [← hAt j, ← hAt k, mul_pow, mul_pow, mul_assoc, mul_assoc, hCross]

/-- On the unramified complement, the normalized ordinary radical
ratios are the cube roots of the ratios of the corresponding branch sections. -/
theorem normalizationComplexAffineRadicalRep_cube_ratio
    (i : MaximalChart) (z : V) (q : normalizationComplexPoints)
    (hq : normalizationComplexProjection q = toricComplexVertexMap i z)
    (hNZ : ∀ j, MvPolynomial.aeval z (hBranchPolynomialSection ℂ i j) ≠ 0) (j k : Fin 4) :
    (q.val.2.rep j / q.val.2.rep k) ^ 3 =
      MvPolynomial.aeval z (hBranchPolynomialSection ℂ i j) /
        MvPolynomial.aeval z (hBranchPolynomialSection ℂ i k) := by
  obtain ⟨hRep, hCross⟩ := normalizationComplexAffineRadicalRep_cube_cross i z q hq hNZ
  rw [div_pow, div_eq_div_iff (pow_ne_zero _ (hRep k)) (hNZ k)]
  rw [mul_comm (MvPolynomial.aeval z (hBranchPolynomialSection ℂ i j))]
  exact hCross j k

end

end Uniruledness.AbelianCover
