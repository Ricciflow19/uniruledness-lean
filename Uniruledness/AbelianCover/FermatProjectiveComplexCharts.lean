import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Uniruledness.AbelianCover.FermatAffineAnalyticCharts
import Uniruledness.AbelianCover.FermatProjectivePointClassification
import Uniruledness.AppendixA.ComplexProjectiveCoordinateTopology

/-!
# The affine Fermat equation in cyclic projective coordinates
-/

namespace Uniruledness.AbelianCover

open Complex Set Topology Uniruledness.AppendixA
open scoped BigOperators LinearAlgebra.Projectivization

noncomputable section

private abbrev J (i : Fin 3) := {j : Fin 3 // j ≠ i}

private theorem cyclicFirst_ne (i : Fin 3) : i + 1 ≠ i := by fin_cases i <;> decide
private theorem cyclicSecond_ne (i : Fin 3) : i + 2 ≠ i := by fin_cases i <;> decide
private theorem cyclicSecond_ne_first (i : Fin 3) : i + 2 ≠ i + 1 := by fin_cases i <;> decide

private theorem cyclic_other (i j : Fin 3) : j ≠ i → j = i + 1 ∨ j = i + 2 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Put the two non-normalized projective coordinates in their
cyclic order. -/
def fermatCyclicAffinePair (i : Fin 3) (w : J i → ℂ) : ℂ × ℂ :=
  (w ⟨i + 1, cyclicFirst_ne i⟩, w ⟨i + 2, cyclicSecond_ne i⟩)

private def cyclicAffineCoordinates (i : Fin 3) (p : ℂ × ℂ) (j : J i) : ℂ :=
  if j.val = i + 1 then p.1 else p.2

/-- Cyclic ordering of the two normalized coordinates gives a
homeomorphism from the projective affine coordinates to `ℂ × ℂ`. -/
def fermatCyclicAffinePairHomeomorph (i : Fin 3) : (J i → ℂ) ≃ₜ ℂ × ℂ where
  toEquiv :=
    { toFun := fermatCyclicAffinePair i
      invFun := cyclicAffineCoordinates i
      left_inv := by
        intro w
        funext j
        rcases cyclic_other i j.val j.property with hj | hj
        · have h : j = ⟨i + 1, cyclicFirst_ne i⟩ := Subtype.ext hj
          simp [h, cyclicAffineCoordinates, fermatCyclicAffinePair]
        · have h : j = ⟨i + 2, cyclicSecond_ne i⟩ := Subtype.ext hj
          simp [h, cyclicAffineCoordinates, fermatCyclicAffinePair, cyclicSecond_ne_first]
      right_inv := by
        intro w
        simp [fermatCyclicAffinePair, cyclicAffineCoordinates, cyclicSecond_ne_first] }
  continuous_toFun := (continuous_apply _).prodMk (continuous_apply _)
  continuous_invFun := by
    apply continuous_pi
    intro j
    by_cases h : j.val = i + 1
    · simpa [cyclicAffineCoordinates, h] using (continuous_fst : Continuous (Prod.fst : ℂ × ℂ → ℂ))
    · simpa [cyclicAffineCoordinates, h] using (continuous_snd : Continuous (Prod.snd : ℂ × ℂ → ℂ))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The homogeneous Fermat equation in each normalized projective
chart is the affine Fermat equation in the cyclic pair. -/
theorem fermatProjectiveEquation_iff_cyclicAffine (i : Fin 3) (w : J i → ℂ) :
    (∑ j, (complexProjectiveCoordinateMap i w).rep j ^ 3) = 0 ↔
      (fermatCyclicAffinePair i w).1 ^ 3 + (fermatCyclicAffinePair i w).2 ^ 3 = -1 := by
  let v := complexProjectiveChartVector i w
  have hv : v ≠ 0 := by
    intro h
    have hAt := congrFun h i
    simpa [v, complexProjectiveChartVector] using hAt
  let q := complexProjectiveCoordinateMap i w
  have hq : Projectivization.mk ℂ q.rep q.rep_ne_zero = Projectivization.mk ℂ v hv :=
    Projectivization.mk_rep q
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ q.rep v q.rep_ne_zero hv).mp hq
  have ha' (j : Fin 3) : q.rep j = (a : ℂ) * v j := (congrFun ha j).symm
  have hSum : (∑ j, q.rep j ^ 3) = (a : ℂ) ^ 3 * ∑ j, v j ^ 3 := by
    simp only [ha', mul_pow, Finset.mul_sum]
  have hNorm : (∑ j, v j ^ 3) =
      1 + (fermatCyclicAffinePair i w).1 ^ 3 + (fermatCyclicAffinePair i w).2 ^ 3 := by
    fin_cases i <;>
      simp [v, complexProjectiveChartVector, fermatCyclicAffinePair, Fin.sum_univ_succ] <;> ring
  change (∑ j, q.rep j ^ 3) = 0 ↔ _
  rw [hSum, mul_eq_zero, or_iff_right (pow_ne_zero 3 a.ne_zero), hNorm]
  constructor <;> intro h <;> linear_combination h

private abbrev P := ℙ ℂ (Fin 3 → ℂ)
private abbrev fermatSet : Set P := {q | (∑ j, q.rep j ^ 3) = 0}

/-- The complex projective Fermat solution space with the induced
topology from complex projective space. -/
abbrev fermatProjectiveComplexCurve := fermatSet

private abbrev cyclicProjectiveMap (i : Fin 3) (p : ℂ × ℂ) :=
  complexProjectiveCoordinateMap i ((fermatCyclicAffinePairHomeomorph i).symm p)

private abbrev cyclicChartVector (i : Fin 3) (p : ℂ × ℂ) :=
  complexProjectiveChartVector i ((fermatCyclicAffinePairHomeomorph i).symm p)

private theorem cyclicChartVector_center (i : Fin 3) (p : ℂ × ℂ) :
    cyclicChartVector i p i = 1 := by simp [complexProjectiveChartVector]

private theorem cyclicChartVector_first (i : Fin 3) (p : ℂ × ℂ) :
    cyclicChartVector i p (i + 1) = p.1 := by
  change complexProjectiveChartVector i (cyclicAffineCoordinates i p) (i + 1) = p.1
  simp [complexProjectiveChartVector, cyclicAffineCoordinates, cyclicFirst_ne]

private theorem cyclicChartVector_second (i : Fin 3) (p : ℂ × ℂ) :
    cyclicChartVector i p (i + 2) = p.2 := by
  change complexProjectiveChartVector i (cyclicAffineCoordinates i p) (i + 2) = p.2
  simp [complexProjectiveChartVector, cyclicAffineCoordinates, cyclicSecond_ne, cyclicSecond_ne_first]

private theorem cyclicChartVector_ne_zero (i : Fin 3) (p : ℂ × ℂ) :
    cyclicChartVector i p ≠ 0 := by
  intro h
  have hAt := congrFun h i
  simpa only [cyclicChartVector_center, Pi.zero_apply, one_ne_zero] using hAt

private theorem cyclic_step_two (i : Fin 3) : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
private theorem cyclic_step_three (i : Fin 3) : i + 1 + 2 = i := by fin_cases i <;> decide
private theorem cyclic_step_three' (i : Fin 3) : i + 2 + 1 = i := by fin_cases i <;> decide
private theorem cyclic_step_four (i : Fin 3) : i + 2 + 2 = i + 1 := by fin_cases i <;> decide

set_option backward.isDefEq.respectTransparency false in
/-- The first cyclic change of normalized projective coordinates
is given by division by the first affine coordinate. -/
theorem fermatCyclicProjectiveMap_change_first (i : Fin 3) (p : ℂ × ℂ) (hx : p.1 ≠ 0) :
    cyclicProjectiveMap (i + 1) (p.2 / p.1, p.1⁻¹) = cyclicProjectiveMap i p := by
  let w := (p.2 / p.1, p.1⁻¹)
  change Projectivization.mk ℂ (cyclicChartVector (i + 1) w) (cyclicChartVector_ne_zero _ _) =
    Projectivization.mk ℂ (cyclicChartVector i p) (cyclicChartVector_ne_zero _ _)
  symm
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨p.1, ?_⟩
  funext j
  change p.1 * cyclicChartVector (i + 1) w j = cyclicChartVector i p j
  by_cases hj : j = i
  · have hAt : cyclicChartVector (i + 1) w i = w.2 :=
      (congrArg (cyclicChartVector (i + 1) w) (cyclic_step_three i).symm).trans
        (cyclicChartVector_second (i + 1) w)
    rw [hj, cyclicChartVector_center, hAt]
    exact mul_inv_cancel₀ hx
  · rcases cyclic_other i j hj with h | h
    · rw [h, cyclicChartVector_center, cyclicChartVector_first, mul_one]
    · have hAt : cyclicChartVector (i + 1) w (i + 2) = w.1 :=
        (congrArg (cyclicChartVector (i + 1) w) (cyclic_step_two i).symm).trans
          (cyclicChartVector_first (i + 1) w)
      rw [h, cyclicChartVector_second, hAt]
      change p.1 * (p.2 / p.1) = p.2
      field_simp

set_option backward.isDefEq.respectTransparency false in
/-- The other cyclic change of normalized projective coordinates
is given by division by the second affine coordinate. -/
theorem fermatCyclicProjectiveMap_change_second (i : Fin 3) (p : ℂ × ℂ) (hy : p.2 ≠ 0) :
    cyclicProjectiveMap (i + 2) (p.2⁻¹, p.1 / p.2) = cyclicProjectiveMap i p := by
  let w := (p.2⁻¹, p.1 / p.2)
  change Projectivization.mk ℂ (cyclicChartVector (i + 2) w) (cyclicChartVector_ne_zero _ _) =
    Projectivization.mk ℂ (cyclicChartVector i p) (cyclicChartVector_ne_zero _ _)
  symm
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨p.2, ?_⟩
  funext j
  change p.2 * cyclicChartVector (i + 2) w j = cyclicChartVector i p j
  by_cases hj : j = i
  · have hAt : cyclicChartVector (i + 2) w i = w.1 :=
      (congrArg (cyclicChartVector (i + 2) w) (cyclic_step_three' i).symm).trans
        (cyclicChartVector_first (i + 2) w)
    rw [hj, cyclicChartVector_center, hAt]
    exact mul_inv_cancel₀ hy
  · rcases cyclic_other i j hj with h | h
    · have hAt : cyclicChartVector (i + 2) w (i + 1) = w.2 :=
        (congrArg (cyclicChartVector (i + 2) w) (cyclic_step_four i).symm).trans
          (cyclicChartVector_second (i + 2) w)
      rw [h, cyclicChartVector_first, hAt]
      change p.2 * (p.1 / p.2) = p.1
      field_simp
    · rw [h, cyclicChartVector_center, cyclicChartVector_second, mul_one]

private theorem cyclicProjectiveMap_mem_iff (i : Fin 3) (p : ℂ × ℂ) :
    cyclicProjectiveMap i p ∈ fermatSet ↔ p.1 ^ 3 + p.2 ^ 3 = -1 := by
  have h := fermatProjectiveEquation_iff_cyclicAffine i ((fermatCyclicAffinePairHomeomorph i).symm p)
  have hPair : fermatCyclicAffinePair i ((fermatCyclicAffinePairHomeomorph i).symm p) = p :=
    (fermatCyclicAffinePairHomeomorph i).apply_symm_apply p
  rw [hPair] at h
  exact h

/-- Include the affine Fermat solution into the normalized
projective chart with index `i`. -/
def fermatProjectiveCyclicChart (i : Fin 3) (p : affineFermatComplexCurve) :
    fermatProjectiveComplexCurve :=
  ⟨cyclicProjectiveMap i p.val, (cyclicProjectiveMap_mem_iff i p.val).mpr p.property⟩

set_option backward.isDefEq.respectTransparency false in
theorem fermatProjectiveCyclicChart_isOpenEmbedding (i : Fin 3) :
    IsOpenEmbedding (fermatProjectiveCyclicChart i) := by
  have hBase : IsOpenEmbedding (cyclicProjectiveMap i) :=
    (complexProjectiveCoordinateMap_isOpenEmbedding i).comp
      (fermatCyclicAffinePairHomeomorph i).symm.isOpenEmbedding
  have hDom : {p : ℂ × ℂ | p.1 ^ 3 + p.2 ^ 3 = -1} = cyclicProjectiveMap i ⁻¹' fermatSet := by
    ext p
    exact (cyclicProjectiveMap_mem_iff i p).symm
  exact (Set.restrictPreimage_isOpenEmbedding fermatSet hBase).comp (Homeomorph.setCongr hDom).isOpenEmbedding

private theorem fermatCyclic_nonzero_pair (w : Fin 3 → ℂ)
    (hw : w ≠ 0) (hEq : (∑ j, w j ^ 3) = 0) :
    ∃ i, w i ≠ 0 ∧ w (i + 2) ≠ 0 := by
  by_contra! h
  have hSum : w 0 ^ 3 + w 1 ^ 3 + w 2 ^ 3 = 0 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hEq
  have hZeros : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := by
    by_cases h0 : w 0 = 0
    · by_cases h1 : w 1 = 0
      · exact ⟨h0, h1, by simpa [h0, h1] using hSum⟩
      · have h2 : w 2 = 0 := by
          by_contra h2
          exact h1 (h 2 h2)
        exact False.elim (h1 (by simpa [h0, h2] using hSum))
    · have h2 : w 2 = 0 := h 0 h0
      have h1 : w 1 = 0 := by
        by_contra h1
        exact h0 (h 1 h1)
      exact False.elim (h0 (by simpa [h1, h2] using hSum))
  apply hw
  funext j
  fin_cases j
  · exact hZeros.1
  · exact hZeros.2.1
  · exact hZeros.2.2

set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every projective Fermat point is in a cyclic affine chart whose
second affine coordinate is nonzero. -/
theorem fermatProjectiveComplexCurve_has_cyclicGraphPoint (q : fermatProjectiveComplexCurve) :
    ∃ (i : Fin 3) (p : affineFermatComplexCurve), fermatProjectiveCyclicChart i p = q ∧ p.val.2 ≠ 0 := by
  obtain ⟨i, hi, h₂⟩ := fermatCyclic_nonzero_pair q.val.rep q.val.rep_ne_zero q.property
  let w (j : J i) := q.val.rep j.val / q.val.rep i
  have hW : complexProjectiveCoordinateMap i w = q.val :=
    complexProjectiveCoordinateMap_normalize q.val i hi
  let p := fermatCyclicAffinePairHomeomorph i w
  have hP : p.1 ^ 3 + p.2 ^ 3 = -1 := by
    change (fermatCyclicAffinePair i w).1 ^ 3 + (fermatCyclicAffinePair i w).2 ^ 3 = -1
    apply (fermatProjectiveEquation_iff_cyclicAffine i w).mp
    rw [hW]
    exact q.property
  refine ⟨i, ⟨p, hP⟩, Subtype.ext ?_, div_ne_zero h₂ hi⟩
  change complexProjectiveCoordinateMap i ((fermatCyclicAffinePairHomeomorph i).symm p) = q.val
  rw [show (fermatCyclicAffinePairHomeomorph i).symm p = w from
    (fermatCyclicAffinePairHomeomorph i).symm_apply_apply w, hW]

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual projective Fermat complex curve is covered by open
coordinate charts with values in the complex line. -/
theorem fermatProjectiveComplexCurve_has_openChart (q : fermatProjectiveComplexCurve) :
    ∃ e : OpenPartialHomeomorph fermatProjectiveComplexCurve ℂ, q ∈ e.source := by
  obtain ⟨i, p, rfl, hp⟩ := fermatProjectiveComplexCurve_has_cyclicGraphPoint q
  letI : Nonempty affineFermatComplexCurve := ⟨p⟩
  obtain ⟨g, ψ, hP, _, _⟩ := affineFermatComplexCurve_has_graphChart p hp
  let f := fermatProjectiveCyclicChart i
  let hf := fermatProjectiveCyclicChart_isOpenEmbedding i
  let e := hf.toOpenPartialHomeomorph f
  refine ⟨e.symm.trans g, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨?_, ?_⟩
  · change f p ∈ e.target
    rw [hf.toOpenPartialHomeomorph_target]
    exact mem_range_self p
  · change e.symm (f p) ∈ g.source
    rwa [hf.toOpenPartialHomeomorph_left_inv f]

end

end Uniruledness.AbelianCover
