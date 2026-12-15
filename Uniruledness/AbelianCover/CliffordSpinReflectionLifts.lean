import Uniruledness.AbelianCover.CliffordPlaneSpinLift
import Uniruledness.AbelianCover.CliffordSpinLinearAction
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Orientation-preserving orthogonal transformations lift to the
Spin group by factoring them into pairs of reflections. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Metric Set Submodule
open scoped InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The negative quadratic form associated with a real inner product. -/
def negativeInnerProductForm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    QuadraticForm ℝ E := LinearMap.BilinMap.toQuadraticMap (-innerₗ E)

private abbrev Q := negativeInnerProductForm E
private abbrev Sphere := sphere (0 : E) 1

omit [FiniteDimensional ℝ E] in
@[simp] theorem negativeInnerProductForm_apply (v : E) :
    Q v = -‖v‖ ^ 2 := by
  change -⟪v, v⟫_ℝ = -‖v‖ ^ 2
  rw [real_inner_self_eq_norm_sq]

private theorem negativeInnerProductForm_polar (v x : E) :
    QuadraticMap.polar Q v x = -(2 * ⟪v, x⟫_ℝ) := by
  change QuadraticMap.polar (LinearMap.BilinMap.toQuadraticMap (-innerₗ E)) v x = _
  rw [LinearMap.BilinMap.polar_toQuadraticMap]
  change -⟪v, x⟫_ℝ + -⟪x, v⟫_ℝ = _
  rw [real_inner_comm x v]
  ring

/-- Reflection in the hyperplane perpendicular to the unit normal. -/
def euclideanUnitReflection (v : Sphere (E := E)) : E ≃ₗᵢ[ℝ] E := reflection (ℝ ∙ (v : E))ᗮ

private theorem euclideanUnitReflection_apply (v : Sphere (E := E)) (x : E) :
    euclideanUnitReflection v x = -(2 * ⟪(v : E), x⟫_ℝ) • (v : E) + x := by
  rw [euclideanUnitReflection, reflection_orthogonal_apply, reflection_singleton_apply, norm_eq_of_mem_sphere v]
  change -(2 • (⟪(v : E), x⟫_ℝ / (1 : ℝ) ^ 2) • (v : E) - x) = _
  rw [one_pow, div_one, neg_sub]
  have hs : 2 • (⟪(v : E), x⟫_ℝ • (v : E)) = (2 * ⟪(v : E), x⟫_ℝ) • (v : E) := by
    rw [two_nsmul, ← add_smul, two_mul]
  rw [hs, neg_smul, sub_eq_add_neg, add_comm]

private theorem euclideanUnitReflection_det (v : Sphere (E := E)) :
    (euclideanUnitReflection v).toLinearMap.det = -1 := by
  rw [euclideanUnitReflection, det_reflection, orthogonal_orthogonal,
    finrank_span_singleton (ne_zero_of_mem_unit_sphere v), pow_one]

private theorem clifford_vector_conjugation_euclideanUnitReflection (v : Sphere (E := E)) (x : E) :
    ι Q (v : E) * ι Q x * star (ι Q (v : E)) = -ι Q (euclideanUnitReflection v x) := by
  have hv : Q (v : E) = -1 := by simp [norm_eq_of_mem_sphere v]
  rw [clifford_negativeUnit_conjugation Q _ _ hv, negativeInnerProductForm_polar,
    euclideanUnitReflection_apply, map_neg]

/-- The product of two unit vectors is a Spin lift of the
composition of the two hyperplane reflections. -/
theorem cliffordSpin_reflectionPair_lift (u v : Sphere (E := E)) :
    ∃ a : spinGroup Q, a.val = ι Q (u : E) * ι Q (v : E) ∧
      ∀ x : E, a.val * ι Q x * star a.val =
        ι Q (euclideanUnitReflection u (euclideanUnitReflection v x)) := by
  have hu : Q (u : E) = -1 := by simp [norm_eq_of_mem_sphere u]
  have hv : Q (v : E) = -1 := by simp [norm_eq_of_mem_sphere v]
  let a : spinGroup Q := ⟨ι Q (u : E) * ι Q (v : E), spinGroup.mem_iff.mpr
    ⟨(pinGroup Q).mul_mem (clifford_negativeUnit_mem_pin Q _ hu) (clifford_negativeUnit_mem_pin Q _ hv),
      ι_mul_ι_mem_evenOdd_zero Q _ _⟩⟩
  refine ⟨a, rfl, fun x => ?_⟩
  calc
    _ = ι Q (u : E) * (ι Q (v : E) * ι Q x * star (ι Q (v : E))) * star (ι Q (u : E)) := by
      change (ι Q (u : E) * ι Q (v : E)) * ι Q x * star (ι Q (u : E) * ι Q (v : E)) = _
      simp only [star_mul, mul_assoc]
    _ = _ := by
      rw [clifford_vector_conjugation_euclideanUnitReflection v x, mul_neg, neg_mul,
        clifford_vector_conjugation_euclideanUnitReflection u (euclideanUnitReflection v x), neg_neg]

private theorem normalize_reflection_list (l : List E) :
    ∃ L : List (Sphere (E := E)), L.length ≤ l.length ∧
      (L.map euclideanUnitReflection).prod = (l.map fun v => reflection (ℝ ∙ v)ᗮ).prod := by
  induction l with
  | nil => exact ⟨[], le_rfl, rfl⟩
  | cons v vs ih =>
    obtain ⟨L, hL, hEq⟩ := ih
    by_cases hv : v = 0
    · subst v
      refine ⟨L, hL.trans (Nat.le_succ _), ?_⟩
      have hTop : (ℝ ∙ (0 : E))ᗮ = ⊤ := by rw [span_zero_singleton, bot_orthogonal_eq_top]
      have hR : reflection (ℝ ∙ (0 : E))ᗮ = 1 := by
        have h := congrArg (fun K : Submodule ℝ E => K.reflection) hTop
        rw [h]
        ext x
        simp [reflection_apply, starProjection_top, two_nsmul]
      rw [hEq, List.map_cons, List.prod_cons, hR, one_mul]
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : Sphere (E := E) := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne'])⟩
      have hSpan : ℝ ∙ (u : E) = ℝ ∙ v := by
        change ℝ ∙ (‖v‖⁻¹ • v) = ℝ ∙ v
        exact span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hn.ne')) v
      refine ⟨u :: L, Nat.succ_le_succ hL, ?_⟩
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, hEq]
      have h := congrArg (fun K : Submodule ℝ E => Kᗮ.reflection) hSpan
      change (ℝ ∙ (u : E))ᗮ.reflection * _ = _
      rw [h]

/-- The determinant of a product of unit-normal reflections records its parity. -/
theorem euclideanUnitReflection_prod_det (L : List (Sphere (E := E))) :
    ((L.map euclideanUnitReflection).prod : E ≃ₗᵢ[ℝ] E).toLinearMap.det = (-1) ^ L.length := by
  induction L with
  | nil => change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = _; simp
  | cons v vs ih =>
    rw [List.map_cons, List.prod_cons]
    change LinearMap.det ((euclideanUnitReflection v).toLinearMap.comp ((vs.map euclideanUnitReflection).prod : E ≃ₗᵢ[ℝ] E).toLinearMap) = _
    rw [LinearMap.det_comp, euclideanUnitReflection_det, ih, List.length_cons, pow_succ']

/-- An even list of unit-normal reflections is lifted by the matching Clifford word. -/
theorem euclideanUnitReflection_list_spin_lift (L : List (Sphere (E := E))) (hL : Even L.length) :
    ∃ a : spinGroup Q, a.val = (L.map fun v : Sphere (E := E) => ι Q (v : E)).prod ∧
      ∀ x : E, a.val * ι Q x * star a.val =
        ι Q (((L.map euclideanUnitReflection).prod : E ≃ₗᵢ[ℝ] E) x) := by
  induction L using List.twoStepInduction with
  | nil => exact ⟨1, rfl, by intro x; simp⟩
  | singleton v => simp at hL
  | cons_cons u v L ih _ =>
    have hL' : Even L.length := by simpa [Nat.even_add] using hL
    obtain ⟨b, hbW, hb⟩ := ih hL'
    obtain ⟨a, haW, ha⟩ := cliffordSpin_reflectionPair_lift u v
    refine ⟨a * b, ?_, fun x => ?_⟩
    · simp only [Submonoid.coe_mul, haW, hbW, List.map_cons, List.prod_cons, mul_assoc]
    · calc
        _ = a.val * (b.val * ι Q x * star b.val) *
          star a.val := by simp only [Submonoid.coe_mul, star_mul, mul_assoc]
        _ = _ := by
          rw [hb, ha]
          rfl

/-- Cartan–Dieudonné gives a list of unit reflections for an
orientation-preserving map, of even length at most the dimension. -/
theorem exists_even_unitReflection_factorization
    (A : E ≃ₗᵢ[ℝ] E) (hA : A.toLinearMap.det = 1) :
    ∃ L : List (Sphere (E := E)), L.length ≤ Module.finrank ℝ E ∧ Even L.length ∧
      A = (L.map euclideanUnitReflection).prod := by
  obtain ⟨l, hlLen, hl⟩ := A.reflections_generate_dim
  obtain ⟨L, hLen, hL⟩ := normalize_reflection_list l
  have hProd : A = (L.map euclideanUnitReflection).prod := hl.trans hL.symm
  have hEven : Even L.length := by
    have hDet := euclideanUnitReflection_prod_det L
    rw [← hProd, hA] at hDet
    exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp hDet.symm
  exact ⟨L, hLen.trans hlLen, hEven, hProd⟩

/-- Each orientation-preserving orthogonal transformation has a
Clifford Spin lift in the negative quadratic-form convention. -/
theorem cliffordSpin_lift_of_det_one
    (A : E ≃ₗᵢ[ℝ] E) (hA : A.toLinearMap.det = 1) :
    ∃ a : spinGroup Q, ∀ x : E,
      a.val * ι Q x * star a.val = ι Q (A x) := by
  obtain ⟨L, _, hEven, hProd⟩ := exists_even_unitReflection_factorization A hA
  obtain ⟨a, _, ha⟩ := euclideanUnitReflection_list_spin_lift L hEven
  exact ⟨a, hProd.symm ▸ ha⟩

end

end Uniruledness.AbelianCover
