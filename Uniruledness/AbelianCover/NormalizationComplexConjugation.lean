import Uniruledness.AbelianCover.ToricComplexConjugation
import Uniruledness.AbelianCover.NormalizationProjectiveRadicalPoint

/-!
# The real structure of the normalized cubic cover
-/

namespace Uniruledness.AbelianCover

open Set Topology Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev a := toricComplexVertexMap
private abbrev c := complexCoordinateConjugation (I := Fin 3)
private abbrev s (i : MaximalChart) (z : V) (b : Fin 4) :=
  MvPolynomial.aeval z (hBranchPolynomialSection ℂ i b)

/-- The actual branch polynomials have integer coefficients and commute with conjugation. -/
theorem hBranchPolynomialSection_conjugation (i : MaximalChart) (z : V) (b : Fin 4) :
    s i (c z) b = starRingEnd ℂ (s i z b) := by
  unfold s hBranchPolynomialSection
  rw [hBranchSection_polynomial]
  simp only [map_sum, MvPolynomial.aeval_monomial, map_mul,
    map_intCast, Finsupp.prod, map_prod, map_pow, complexCoordinateConjugation_apply]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The homogeneous radical equations hold at every point, including ramified fibers. -/
theorem normalizationComplexRadicalRep_cube (i : MaximalChart) (z : V) (q : Z)
    (hq : normalizationComplexProjection q = a i z) :
    ∃ scale : ℂ, scale ≠ 0 ∧ ∀ b, q.val.2.rep b ^ 3 = scale * s i z b := by
  obtain ⟨C, hC⟩ := toricComplexVertexPoint_exists_transverse_domain i z
  let ha := toricComplexVertexMap_openEmbedding i
  obtain ⟨E, _, hBase, hRad, hRange⟩ := C.complexPolynomialSolutions_has_normalizationChart_with_projective_coordinates
    (a i) ha (toricComplexVertexMap_schemePoint i)
  have hIn : q ∈ range E := by rw [hRange]; exact ⟨z, hC, hq.symm⟩
  obtain ⟨t, ht⟩ := hIn
  have hZ : t.val.1 = z := ha.injective ((hBase t).symm.trans
    ((congrArg normalizationComplexProjection ht).trans hq))
  let w := branchComplexRadicalVector C.perm t.val.2
  let d := C.perm 3
  have hd : s i z d ≠ 0 := by
    rw [← hZ]
    exact t.property.2.1
  have hCube (b : Fin 4) : w b ^ 3 = s i z b / s i z d := by
    rw [← C.perm.apply_symm_apply b]
    refine Fin.lastCases ?_ (fun l => ?_) (C.perm.symm b)
    · change branchComplexRadicalVector C.perm t.val.2 (C.perm 3) ^ 3 = s i z d / s i z d
      simp [hd]
    · change branchComplexRadicalVector C.perm t.val.2 (C.perm l.castSucc) ^ 3 = _
      rw [branchComplexRadicalVector_numerator, ← hZ]
      exact t.property.2.2 l
  have hRep : q.val.2 = Projectivization.mk ℂ w (branchComplexRadicalVector_ne_zero C.perm t.val.2) := by
    rw [← ht, hRad, branchComplexProjectiveChart_eq_mk_radicalVector]
  obtain ⟨scale, hScale⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp
    ((Projectivization.mk_rep q.val.2).trans hRep)
  have hScaleNZ : scale ≠ 0 := by
    intro h
    apply q.val.2.rep_ne_zero
    rw [← hScale, h, zero_smul]
  refine ⟨scale ^ 3 / s i z d, div_ne_zero (pow_ne_zero _ hScaleNZ) hd, fun b => ?_⟩
  have hAt : scale * w b = q.val.2.rep b := congrFun hScale b
  rw [← hAt, mul_pow, hCube]
  ring

private theorem normalizationComplexConjugation_mem (q : Z) :
    ((toricComplexConjugation (normalizationComplexProjection q)).val,
      complexProjectiveConjugation q.val.2) ∈ normalizationComplexPoints := by
  obtain ⟨i, z, hz⟩ := toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.1
    (normalizationComplexProjection q)
  change a i z = normalizationComplexProjection q at hz
  obtain ⟨scale, hs, hV⟩ := normalizationComplexRadicalRep_cube i z q hz.symm
  rw [← hz, toricComplexConjugation_vertexMap, ← Projectivization.mk_rep q.val.2,
    complexProjectiveConjugation_mk]
  apply normalizationProjectiveRadicalPoint_mem i (c z) _ _ (starRingEnd ℂ scale)
    ((map_ne_zero (starRingEnd ℂ)).mpr hs)
  intro b
  change complexCoordinateConjugation q.val.2.rep b ^ 3 = starRingEnd ℂ scale * s i (c z) b
  rw [complexCoordinateConjugation_apply, ← map_pow, hV, map_mul, hBranchPolynomialSection_conjugation]

/-- Conjugation on the normalization is induced by the real structure
of its toric base and ordinary conjugation of the projective radicals. -/
def normalizationComplexConjugation (q : Z) : Z :=
  ⟨((toricComplexConjugation (normalizationComplexProjection q)).val,
    complexProjectiveConjugation q.val.2), normalizationComplexConjugation_mem q⟩

@[simp] theorem normalizationComplexConjugation_projection (q : Z) :
    normalizationComplexProjection (normalizationComplexConjugation q) =
      toricComplexConjugation (normalizationComplexProjection q) := rfl

@[simp] theorem normalizationComplexConjugation_radicals (q : Z) :
    (normalizationComplexConjugation q).val.2 = complexProjectiveConjugation q.val.2 := rfl

theorem normalizationComplexConjugation_continuous : Continuous normalizationComplexConjugation :=
  ((continuous_subtype_val.comp (toricComplexConjugation_continuous.comp normalizationComplexProjection_continuous)).prodMk
    (complexProjectiveConjugation_continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

@[simp] theorem normalizationComplexConjugation_involutive (q : Z) :
    normalizationComplexConjugation (normalizationComplexConjugation q) = q := by
  apply Subtype.ext
  apply Prod.ext
  · change (toricComplexConjugation (normalizationComplexProjection (normalizationComplexConjugation q))).val = q.val.1
    rw [normalizationComplexConjugation_projection, toricComplexConjugation_involutive]
    rfl
  · simp

/-- The involutive homeomorphism of the actual normalized projective model. -/
def normalizationComplexConjugationHomeomorph : Z ≃ₜ Z where
  toFun := normalizationComplexConjugation
  invFun := normalizationComplexConjugation
  left_inv := normalizationComplexConjugation_involutive
  right_inv := normalizationComplexConjugation_involutive
  continuous_toFun := normalizationComplexConjugation_continuous
  continuous_invFun := normalizationComplexConjugation_continuous

end

end Uniruledness.AbelianCover
