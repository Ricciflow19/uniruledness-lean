import Uniruledness.AbelianCover.NormalizationComplexConjugation
import Mathlib.Topology.Order.IntermediateValue

/-!
# The real fixed locus of the odd cubic cover
-/

namespace Uniruledness.AbelianCover

open Set Topology Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev a := toricComplexVertexMap
private abbrev c := complexCoordinateConjugation (I := Fin 3)
private abbrev Y := toricComplexPoints
private abbrev Z := normalizationComplexPoints
private abbrev σ := toricComplexConjugation
private abbrev τ := normalizationComplexConjugation
private abbrev p := normalizationComplexProjection
local instance toricProjectiveT2 : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) :=
  complexProjectivization_t2Space ToricHomogeneousIndex

local instance branchProjectiveT2 : T2Space (ℙ ℂ (Fin 4 → ℂ)) :=
  complexProjectivization_t2Space (Fin 4)

private abbrev s (i : MaximalChart) (z : V) (b : Fin 4) :=
  MvPolynomial.aeval z (hBranchPolynomialSection ℂ i b)

/-- The actual fixed-point subspace of the toric real structure. -/
def toricRealPoints : Set Y := {y | σ y = y}

/-- The actual fixed-point subspace of the normalization's real structure. -/
def normalizationRealPoints : Set Z := {q | τ q = q}

theorem toricRealPoints_isClosed : IsClosed toricRealPoints :=
  isClosed_eq toricComplexConjugation_continuous continuous_id

theorem normalizationRealPoints_isClosed : IsClosed normalizationRealPoints :=
  isClosed_eq normalizationComplexConjugation_continuous continuous_id

instance normalizationRealPoints_compactSpace : CompactSpace normalizationRealPoints :=
  isCompact_iff_compactSpace.mp normalizationRealPoints_isClosed.isCompact

/-- A toric vertex chart represents a real point exactly when its coordinates are real. -/
theorem toricComplexVertexMap_mem_realPoints_iff (i : MaximalChart) (z : V) :
    a i z ∈ toricRealPoints ↔ ∀ k, ((z k).re : ℂ) = z k := by
  change toricComplexConjugation (toricComplexVertexMap i z) = toricComplexVertexMap i z ↔ _
  rw [toricComplexConjugation_vertexMap]
  have h := (toricComplexVertexMap_openEmbedding i).injective.eq_iff (a := c z) (b := z)
  rw [h]
  simp only [funext_iff, complexCoordinateConjugation_apply, Complex.conj_eq_iff_re]

private theorem real_cube_exists (x : ℝ) : ∃ t : ℝ, t ^ 3 = x := by
  let r := |x| + 1
  have hr : 0 ≤ r := by positivity
  have h₁ : 1 ≤ r := by dsimp [r]; linarith [abs_nonneg x]
  have h₂ : r ≤ r ^ 3 := by nlinarith [mul_nonneg hr (show 0 ≤ r ^ 2 - 1 by nlinarith)]
  have hLo : (-r) ^ 3 ≤ x := by nlinarith [neg_abs_le x]
  have hHi : x ≤ r ^ 3 := (le_abs_self x).trans (by dsimp [r] at h₂ ⊢; linarith)
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (neg_le_self hr)
    (continuous_id.pow 3).continuousOn ⟨hLo, hHi⟩
  exact ⟨t, ht⟩

private theorem real_complex_cube_exists (x : ℂ) (hx : starRingEnd ℂ x = x) :
    ∃ t : ℂ, starRingEnd ℂ t = t ∧ t ^ 3 = x := by
  obtain ⟨r, hr⟩ := real_cube_exists x.re
  refine ⟨(r : ℂ), Complex.conj_ofReal r, ?_⟩
  rw [← Complex.ofReal_pow, hr, (Complex.conj_eq_iff_re.mp hx)]

private theorem real_complex_cube_injective {x y : ℂ} (hx : starRingEnd ℂ x = x)
    (hy : starRingEnd ℂ y = y) (h : x ^ 3 = y ^ 3) : x = y := by
  have hX := Complex.conj_eq_iff_re.mp hx
  have hY := Complex.conj_eq_iff_re.mp hy
  rw [← hX, ← hY, ← Complex.ofReal_pow, ← Complex.ofReal_pow] at h
  have hh := Complex.ofReal_injective h
  have hR : x.re = y.re := (show Odd (3 : ℕ) by decide).strictMono_pow.injective hh
  rw [← hX, ← hY, hR]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The real normalization has exactly one real point over each real toric point. -/
theorem normalizationRealPoint_existsUnique_over (y : Y) (hy : y ∈ toricRealPoints) :
    ∃! q : Z, q ∈ normalizationRealPoints ∧ p q = y := by
  obtain ⟨i, z, rfl⟩ := toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.1 y
  have hZ : c z = z := (toricComplexVertexMap_openEmbedding i).injective
    ((toricComplexConjugation_vertexMap i z).symm.trans hy)
  obtain ⟨C, hC⟩ := toricComplexVertexPoint_exists_transverse_domain i z
  let a := toricComplexVertexMap i
  let d := C.perm 3
  let := C.ground
  obtain ⟨g, hG, _⟩ := (C.complexBaseDomain_iff_existsUnique z).mp hC
  have hd : s i z d ≠ 0 := by
    have h := C.eval_branchSections g (C.perm 3)
    rw [hG, C.denominator_eq] at h
    change g ↑C.denominator = s i z d at h
    rw [← h]
    exact isUnit_iff_ne_zero.mp (C.denominator.isUnit.map g)
  have hS (b : Fin 4) : starRingEnd ℂ (s i z b) = s i z b := by
    exact (hBranchPolynomialSection_conjugation i z b).symm.trans (congrArg (fun w => s i w b) hZ)
  let R (j : Fin 3) := s i z (C.perm j.castSucc) / s i z d
  have hR (j : Fin 3) : starRingEnd ℂ (R j) = R j := by simp only [R, map_div₀, hS]
  choose u huReal huCube using fun j => real_complex_cube_exists (R j) (hR j)
  let t : C.complexPolynomialSolutions := ⟨(z, u), hC, hd, huCube⟩
  obtain ⟨E, _, hBase, hRad, hRange⟩ := C.complexPolynomialSolutions_has_normalizationChart_with_projective_coordinates
    a (toricComplexVertexMap_openEmbedding i) (toricComplexVertexMap_schemePoint i)
  have hEReal : E t ∈ normalizationRealPoints := by
    apply Subtype.ext
    apply Prod.ext
    · change (toricComplexConjugation (normalizationComplexProjection (E t))).val =
          (normalizationComplexProjection (E t)).val
      rw [hBase]
      change (toricComplexConjugation (toricComplexVertexMap i z)).val = (toricComplexVertexMap i z).val
      rw [toricComplexConjugation_vertexMap]
      exact congrArg (fun v => (a v).val) hZ
    · rw [normalizationComplexConjugation_radicals, hRad, complexProjectiveConjugation_branchChart]
      exact congrArg (branchComplexProjectiveChart C.perm) (funext huReal)
  refine ⟨E t, ⟨hEReal, hBase t⟩, fun q hq => ?_⟩
  have hIn : q ∈ range E := by rw [hRange]; exact ⟨z, hC, hq.2.symm⟩
  obtain ⟨v, rfl⟩ := hIn
  have hV : v.val.1 = z := (toricComplexVertexMap_openEmbedding i).injective ((hBase v).symm.trans hq.2)
  have hW : c v.val.2 = v.val.2 := by
    have h := congrArg (fun q : Z => q.val.2) hq.1
    rw [normalizationComplexConjugation_radicals, hRad, complexProjectiveConjugation_branchChart] at h
    exact (branchComplexProjectiveChart_isOpenEmbedding C.perm).injective h
  have hU : v.val.2 = u := by
    funext j
    apply real_complex_cube_injective (congrFun hW j) (huReal j)
    have h := v.property.2.2 j
    change v.val.2 j ^ 3 = s i v.val.1 (C.perm j.castSucc) / s i v.val.1 d at h
    rw [hV] at h
    exact h.trans (huCube j).symm
  exact congrArg E (Subtype.ext (Prod.ext hV hU))

/-- Projection between the fixed loci is a homeomorphism. In particular,
ramification does not change the topological real locus of this odd cover. -/
def normalizationRealProjectionHomeomorph : normalizationRealPoints ≃ₜ toricRealPoints := by
  let f (q : normalizationRealPoints) : toricRealPoints :=
    ⟨p q.val, (normalizationComplexConjugation_projection q.val).symm.trans (congrArg p q.property)⟩
  have hf : Continuous f := (normalizationComplexProjection_continuous.comp continuous_subtype_val).subtype_mk _
  have hBij : Function.Bijective f := by
    constructor
    · intro q r h
      have hBase : p q.val = p r.val := congrArg Subtype.val h
      obtain ⟨x, _, hUni⟩ := normalizationRealPoint_existsUnique_over (p q.val) (f q).property
      exact Subtype.ext ((hUni q.val ⟨q.property, rfl⟩).trans (hUni r.val ⟨r.property, hBase.symm⟩).symm)
    · intro y
      obtain ⟨q, hq, _⟩ := normalizationRealPoint_existsUnique_over y.val y.property
      exact ⟨⟨q, hq.1⟩, Subtype.ext hq.2⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hBij) hf

end

end Uniruledness.AbelianCover
