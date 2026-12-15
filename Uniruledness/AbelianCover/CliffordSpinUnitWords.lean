import Uniruledness.AbelianCover.CliffordSpinDoubleFibers

/-! Euclidean Spin elements are signed products of an even number
of unit vectors. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Metric Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev Q := negativeInnerProductForm E
private abbrev Sphere := sphere (0 : E) 1

/-- The Clifford product of a list of Euclidean unit vectors. -/
def cliffordUnitWord (l : List (Sphere (E := E))) :
    CliffordAlgebra (negativeInnerProductForm E) :=
  (l.map fun v : Sphere (E := E) => ι (negativeInnerProductForm E) (v : E)).prod

@[simp] theorem cliffordUnitWord_nil : cliffordUnitWord ([] : List (Sphere (E := E))) = 1 := rfl

@[simp] theorem cliffordUnitWord_cons (v : Sphere (E := E)) (l : List (Sphere (E := E))) :
    cliffordUnitWord (v :: l) = ι Q (v : E) * cliffordUnitWord l := rfl

@[simp] theorem cliffordUnitWord_append (l m : List (Sphere (E := E))) :
    cliffordUnitWord (l ++ m) = cliffordUnitWord l * cliffordUnitWord m := by
  rw [cliffordUnitWord, List.map_append, List.prod_append]
  rfl

private theorem clifford_unit_value (v : Sphere (E := E)) : Q (v : E) = -1 := by
  simp [norm_eq_of_mem_sphere v]

private theorem cliffordUnitWord_mem_pin (l : List (Sphere (E := E))) :
    cliffordUnitWord l ∈ pinGroup Q := by
  induction l with
  | nil => exact (pinGroup Q).one_mem
  | cons v l ih =>
    rw [cliffordUnitWord_cons]
    exact (pinGroup Q).mul_mem (clifford_negativeUnit_mem_pin Q _ (clifford_unit_value v)) ih

private theorem cliffordUnitWord_involute (l : List (Sphere (E := E))) :
    involute (cliffordUnitWord l) = ((-1 : ℝ) ^ l.length) • cliffordUnitWord l := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [cliffordUnitWord_cons, map_mul, involute_ι, ih, mul_smul_comm, neg_mul,
      List.length_cons, pow_succ, mul_neg_one, neg_smul, smul_neg]

private def normalizedUnitSphere (v : E) (hv : v ≠ 0) : Sphere (E := E) :=
  ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne'])⟩

private theorem clifford_vector_eq_scaled_unit (v : E) (hv : v ≠ 0) :
    ι Q v = ‖v‖ • ι Q ((normalizedUnitSphere v hv : Sphere (E := E)) : E) := by
  rw [← map_smul]
  congr 1
  change v = ‖v‖ • (‖v‖⁻¹ • v)
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

set_option maxHeartbeats 8500000 in
private theorem lipschitzGroup_exists_scaled_unitWord
    (a : (CliffordAlgebra Q)ˣ) (ha : a ∈ lipschitzGroup Q) :
    ∃ (r : ℝ) (l : List (Sphere (E := E))), a.val = r • cliffordUnitWord l := by
  unfold lipschitzGroup at ha
  induction ha using Subgroup.closure_induction'' with
  | mem a ha =>
    obtain ⟨v, hv⟩ := ha
    have hvNe : v ≠ 0 := by
      intro h
      rw [h, map_zero] at hv
      exact a.ne_zero hv.symm
    exact ⟨‖v‖, [normalizedUnitSphere v hvNe], by
      simpa only [cliffordUnitWord_cons, cliffordUnitWord_nil, mul_one] using
        hv.symm.trans (clifford_vector_eq_scaled_unit v hvNe)⟩
  | inv_mem a ha =>
    obtain ⟨v, hv⟩ := ha
    have hvNe : v ≠ 0 := by
      intro h
      rw [h, map_zero] at hv
      exact a.ne_zero hv.symm
    let u := normalizedUnitSphere v hvNe
    have hUnit : ι Q (u : E) * ι Q (u : E) = -1 := by
      rw [ι_sq_scalar, clifford_unit_value, map_neg, map_one]
    let b := (-‖v‖⁻¹ : ℝ) • ι Q (u : E)
    have hb : a.val * b = 1 := by
      rw [← hv, clifford_vector_eq_scaled_unit v hvNe]
      change (‖v‖ • ι Q (u : E)) * ((-‖v‖⁻¹ : ℝ) • ι Q (u : E)) = 1
      rw [smul_mul_smul_comm, hUnit, mul_neg, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hvNe), neg_smul, one_smul, neg_neg]
    have hInv : a⁻¹.val = b := by
      calc
        a⁻¹.val = a⁻¹.val * (a.val * b) := by rw [hb, mul_one]
        _ = b := by rw [← mul_assoc, a.inv_mul, one_mul]
    exact ⟨-‖v‖⁻¹, [u], by simpa only [cliffordUnitWord_cons, cliffordUnitWord_nil, mul_one] using hInv⟩
  | one => exact ⟨1, [], by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨r, l, hr⟩ := ha
    obtain ⟨s, m, hs⟩ := hb
    exact ⟨r * s, l ++ m, by
      simp only [Units.val_mul, hr, hs, cliffordUnitWord_append, smul_mul_smul_comm]⟩

set_option maxHeartbeats 6800000 in
/-- Every Euclidean Spin element has a signed factorization into an
even number of unit vectors. -/
theorem cliffordSpin_exists_even_unitWord (a : spinGroup Q) :
    ∃ l : List (Sphere (E := E)), Even l.length ∧
      (a.val = cliffordUnitWord l ∨ a.val = -cliffordUnitWord l) := by
  let A := spinGroup.toUnits (Q := Q) a
  have hA : A ∈ lipschitzGroup Q := spinGroup.units_mem_lipschitzGroup a.property
  obtain ⟨r, l, hr⟩ := lipschitzGroup_exists_scaled_unitWord A hA
  change a.val = r • cliffordUnitWord l at hr
  let w := cliffordUnitWord l
  have hW : star w * w = 1 := pinGroup.star_mul_self_of_mem (cliffordUnitWord_mem_pin l)
  have hR : r * r = 1 := by
    have hUnit := spinGroup.star_mul_self_of_mem a.property
    rw [hr, CliffordAlgebra.star_smul, smul_mul_smul_comm, hW,
      ← Algebra.algebraMap_eq_smul_one, ← map_one (algebraMap ℝ (CliffordAlgebra Q))] at hUnit
    exact FaithfulSMul.algebraMap_injective ℝ (CliffordAlgebra Q) hUnit
  have hSign : r = 1 ∨ r = -1 := by
    have h := mul_eq_zero.mp (show (r - 1) * (r + 1) = 0 by nlinarith)
    exact h.imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  have hPar : Even l.length := by
    have hInv := spinGroup.involute_eq a.property
    rw [hr, map_smul, cliffordUnitWord_involute, smul_smul, mul_comm,
      ← smul_smul, ← hr] at hInv
    have hOne : ((-1 : ℝ) ^ l.length) = 1 := by
      have hNonzero : a.val ≠ 0 := by
        intro hz
        have h := spinGroup.star_mul_self_of_mem a.property
        rw [hz, mul_zero] at h
        exact zero_ne_one h
      exact (smul_left_injective ℝ hNonzero) (hInv.trans (one_smul ℝ _).symm)
    exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp hOne
  refine ⟨l, hPar, ?_⟩
  rcases hSign with h | h
  · exact Or.inl (by rw [hr, h, one_smul])
  · exact Or.inr (by rw [hr, h, neg_one_smul])

end

end Uniruledness.AbelianCover
