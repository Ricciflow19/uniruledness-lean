import Uniruledness.AbelianCover.NormalizationComplexAffineRadicalRatios

/-!
# The projective radical equations characterize candidate points on the cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

private abbrev V := Fin 3 → ℂ

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationBranchDenominator_ne_zero {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i)
    (z : V) (hz : z ∈ C.complexBaseDomain) :
    MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (C.perm 3)) ≠ 0 := by
  let := C.ground
  obtain ⟨g, hZ, _⟩ := (C.complexBaseDomain_iff_existsUnique z).mp hz
  have h := C.eval_branchSections g (C.perm 3)
  rw [hZ, C.denominator_eq] at h
  rw [← h]
  exact isUnit_iff_ne_zero.mp (C.denominator.isUnit.map g)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 21000000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the coordinate cubes of a projective radical vector equal a
nonzero scalar multiple of the section values, it defines a point of the normalization. -/
theorem normalizationProjectiveRadicalPoint_mem (i : MaximalChart) (z : V)
    (v : Fin 4 → ℂ) (hv : v ≠ 0) (scale : ℂ) (hScale : scale ≠ 0)
    (hV : ∀ b, v b ^ 3 = scale * MvPolynomial.aeval z (hBranchPolynomialSection ℂ i b)) :
    ((toricComplexVertexMap i z).val, Projectivization.mk ℂ v hv) ∈
      projectiveProductComplexPointImage normalizationComplexProjectiveEmbedding := by
  obtain ⟨C, hC⟩ := toricComplexVertexPoint_exists_transverse_domain i z
  let d := C.perm 3
  have hs : MvPolynomial.aeval z (hBranchPolynomialSection ℂ i d) ≠ 0 :=
    normalizationBranchDenominator_ne_zero C z hC
  have hd : v d ≠ 0 := by
    intro h
    have hc := hV d
    rw [h, zero_pow (by decide : (3 : ℕ) ≠ 0)] at hc
    exact (mul_ne_zero hScale hs) hc.symm
  let w (k : Fin 3) := v (C.perm k.castSucc) / v d
  have hW (k : Fin 3) : w k ^ 3 =
      MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (C.perm k.castSucc)) /
        MvPolynomial.aeval z (hBranchPolynomialSection ℂ i d) := by
    dsimp only [w]
    rw [div_pow, hV, hV, mul_div_mul_left _ _ hScale]
  let t : C.complexPolynomialSolutions := ⟨(z, w), hC, hs, hW⟩
  let a := toricComplexVertexMap i
  obtain ⟨E, _, hBase, hRad, _⟩ := C.complexPolynomialSolutions_has_normalizationChart_with_projective_coordinates
    a (toricComplexVertexMap_openEmbedding i) (toricComplexVertexMap_schemePoint i)
  let W := branchComplexRadicalVector C.perm w
  have hVec : v d • W = v := by
    funext j
    let k := C.perm.symm j
    have hk : C.perm k = j := C.perm.apply_symm_apply j
    rw [← hk]
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp [d, W]
    · change v d * branchComplexRadicalVector C.perm w (C.perm k.castSucc) = _
      rw [branchComplexRadicalVector_numerator]
      exact mul_div_cancel₀ _ hd
  have hProj : Projectivization.mk ℂ v hv = Projectivization.mk ℂ W (branchComplexRadicalVector_ne_zero C.perm w) :=
    (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨v d, hVec⟩
  have hPair : (E t).val = ((a z).val, Projectivization.mk ℂ v hv) := by
    apply Prod.ext
    · exact congrArg Subtype.val (hBase t)
    · rw [hRad t, branchComplexProjectiveChart_eq_mk_radicalVector]
      exact hProj.symm
  exact hPair ▸ (E t).property

end

end Uniruledness.AbelianCover
