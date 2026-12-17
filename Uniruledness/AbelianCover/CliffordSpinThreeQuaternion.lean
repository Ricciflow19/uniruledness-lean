import Uniruledness.AbelianCover.CliffordSpinIsometryMap
import Uniruledness.AbelianCover.CliffordPlaneSpinLift
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs

/-! The even Clifford algebra in negative Euclidean rank three is the
quaternions. Its Spin elements are exactly the unit quaternions. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra CliffordAlgebra.EquivEven
open scoped Quaternion

noncomputable section

private abbrev Q₂ := CliffordAlgebraQuaternion.Q (-1 : ℝ) (-1)

/-- Negative Euclidean quadratic form on three real coordinates. -/
abbrev spinThreeForm := Q' Q₂

/-- The quaternion identification of the even algebra in rank three. -/
def quaternionEquivSpinThreeEven : ℍ[ℝ] ≃ₐ[ℝ] even spinThreeForm :=
  CliffordAlgebraQuaternion.equiv.symm.trans (equivEven Q₂)

/-- The associated quaternion embedding into the full Clifford algebra. -/
def quaternionToSpinThreeClifford : ℍ[ℝ] →ₐ[ℝ] CliffordAlgebra spinThreeForm :=
  (even spinThreeForm).val.comp quaternionEquivSpinThreeEven.toAlgHom

private theorem quaternionToSpinThreeClifford_eq (q : ℍ[ℝ]) :
    quaternionToSpinThreeClifford q = toEven Q₂ (CliffordAlgebraQuaternion.ofQuaternion q) := rfl

private theorem quaternionToSpinThreeClifford_injective :
    Function.Injective quaternionToSpinThreeClifford :=
  Subtype.val_injective.comp quaternionEquivSpinThreeEven.injective

private theorem quaternionToSpinThreeClifford_star (q : ℍ[ℝ]) :
    quaternionToSpinThreeClifford (star q) = star (quaternionToSpinThreeClifford q) := by
  rw [quaternionToSpinThreeClifford_eq, quaternionToSpinThreeClifford_eq,
    CliffordAlgebraQuaternion.ofQuaternion_star, CliffordAlgebra.star_def',
    CliffordAlgebra.star_def', ← reverse_involute, coe_toEven_reverse_involute]
  have hEven : reverse ((toEven Q₂ (CliffordAlgebraQuaternion.ofQuaternion q)).val) ∈
      evenOdd spinThreeForm 0 := by
    rw [reverse_mem_evenOdd_iff]
    exact (toEven Q₂ (CliffordAlgebraQuaternion.ofQuaternion q)).property
  exact (involute_eq_of_mem_even hEven).symm

private theorem spinThreeForm_apply (v : (ℝ × ℝ) × ℝ) :
    spinThreeForm v = -(v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2) := by
  rw [Q'_apply, CliffordAlgebraQuaternion.Q_apply]
  ring

private theorem spinThree_negPair_mem_spin (u v : (ℝ × ℝ) × ℝ)
    (hu : spinThreeForm u = -1) (hv : spinThreeForm v = -1) :
    -(ι spinThreeForm u * ι spinThreeForm v) ∈ spinGroup spinThreeForm := by
  rw [← mul_neg, ← map_neg (ι spinThreeForm)]
  refine spinGroup.mem_iff.mpr ⟨?_, ι_mul_ι_mem_evenOdd_zero _ _ _⟩
  exact (pinGroup spinThreeForm).mul_mem (clifford_negativeUnit_mem_pin _ _ hu)
    (clifford_negativeUnit_mem_pin _ _ (by simpa using hv))

private theorem spinThree_noK (a b c : ℝ) :
    quaternionToSpinThreeClifford ⟨a, b, c, 0⟩ =
      -(e0 Q₂ * ι spinThreeForm ((-b, -c), a)) := by
  rw [quaternionToSpinThreeClifford_eq, CliffordAlgebraQuaternion.ofQuaternion_mk,
    ι_eq_v_add_smul_e0]
  have hV : v Q₂ (-b, -c) = -(b • v Q₂ (1, 0) + c • v Q₂ (0, 1)) := by
    rw [← map_smul, ← map_smul, ← map_add, ← map_neg]
    congr 1
    ext <;> simp
  simp only [zero_smul, add_zero, map_add, AlgHom.commutes, map_smul,
    Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_algebraMap, toEven_ι,
    hV, mul_add, mul_neg, mul_smul_comm, e0_mul_e0, smul_neg, neg_add, neg_neg]
  rw [Algebra.algebraMap_eq_smul_one]
  abel

private theorem spinThree_noIJ (a d : ℝ) :
    quaternionToSpinThreeClifford ⟨a, 0, 0, d⟩ =
      -(v Q₂ (1, 0) * ι spinThreeForm ((a, -d), 0)) := by
  rw [quaternionToSpinThreeClifford_eq, CliffordAlgebraQuaternion.ofQuaternion_mk,
    ι_eq_v_add_smul_e0]
  have hV : v Q₂ (a, -d) = a • v Q₂ (1, 0) - d • v Q₂ (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_sub]
    congr 1
    ext <;> simp
  have hSquare : v Q₂ (1, 0) * v Q₂ (1, 0) = -1 := by
    rw [v_sq_scalar, CliffordAlgebraQuaternion.Q_apply]
    norm_num
  have hProd : (e0 Q₂ * v Q₂ (1, 0)) * (e0 Q₂ * v Q₂ (0, 1)) =
      v Q₂ (1, 0) * v Q₂ (0, 1) := by
    rw [← mul_assoc, e0_mul_v_mul_e0]
  simp only [zero_smul, add_zero, map_add, AlgHom.commutes, map_smul, map_mul,
    Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_algebraMap, Subalgebra.coe_mul,
    toEven_ι, hV, hProd, mul_sub, mul_smul_comm, hSquare, smul_neg, neg_sub]
  rw [Algebra.algebraMap_eq_smul_one, sub_neg_eq_add, add_comm]

private theorem spinThree_noK_mem (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    quaternionToSpinThreeClifford ⟨a, b, c, 0⟩ ∈ spinGroup spinThreeForm := by
  rw [spinThree_noK]
  apply spinThree_negPair_mem_spin
  · norm_num [spinThreeForm_apply]
  · rw [spinThreeForm_apply]
    dsimp only
    nlinarith

private theorem spinThree_noIJ_mem (a d : ℝ) (h : a ^ 2 + d ^ 2 = 1) :
    quaternionToSpinThreeClifford ⟨a, 0, 0, d⟩ ∈ spinGroup spinThreeForm := by
  rw [spinThree_noIJ]
  apply spinThree_negPair_mem_spin
  · norm_num [spinThreeForm_apply]
  · rw [spinThreeForm_apply]
    dsimp only
    nlinarith

/-- The quaternion embedding takes precisely the unit quaternions to
Spin elements. -/
theorem quaternionToSpinThreeClifford_mem_iff (q : ℍ[ℝ]) :
    quaternionToSpinThreeClifford q ∈ spinGroup spinThreeForm ↔ Quaternion.normSq q = 1 := by
  constructor
  · intro h
    have hUnit := spinGroup.mul_star_self_of_mem h
    rw [← quaternionToSpinThreeClifford_star, ← map_mul, Quaternion.self_mul_star,
      ← map_one quaternionToSpinThreeClifford] at hUnit
    exact Quaternion.coe_injective (quaternionToSpinThreeClifford_injective hUnit)
  · intro h
    by_cases hz : q.re ^ 2 + q.imK ^ 2 = 0
    · have hr : q.re = 0 := by nlinarith [sq_nonneg q.imK]
      have hk : q.imK = 0 := by nlinarith [sq_nonneg q.re]
      rw [Quaternion.normSq_def', hr, hk] at h
      have hQ : q = ⟨0, q.imI, q.imJ, 0⟩ := by ext <;> simp [hr, hk]
      rw [hQ]
      exact spinThree_noK_mem 0 _ _ (by nlinarith)
    · let s := Real.sqrt (q.re ^ 2 + q.imK ^ 2)
      have hs : s ≠ 0 := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hz))
      have hSq : s ^ 2 = q.re ^ 2 + q.imK ^ 2 := Real.sq_sqrt (by positivity)
      let v : ℍ[ℝ] := ⟨q.re / s, 0, 0, q.imK / s⟩
      have hv : (q.re / s) ^ 2 + (q.imK / s) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, ← hSq, div_self (pow_ne_zero 2 hs)]
      have hvNorm : Quaternion.normSq v = 1 := by
        simpa [Quaternion.normSq_def', v] using hv
      have hvSpin : quaternionToSpinThreeClifford v ∈ spinGroup spinThreeForm :=
        spinThree_noIJ_mem _ _ hv
      let p := q * star v
      have hpK : p.imK = 0 := by
        rw [Quaternion.imK_mul]
        dsimp [v]
        ring
      have hpNorm : Quaternion.normSq p = 1 := by
        rw [map_mul, Quaternion.normSq_star, h, hvNorm, one_mul]
      have hpSpin : quaternionToSpinThreeClifford p ∈ spinGroup spinThreeForm := by
        have hP : p = ⟨p.re, p.imI, p.imJ, 0⟩ := by ext <;> simp [hpK]
        rw [hP]
        apply spinThree_noK_mem
        simpa only [Quaternion.normSq_def', hpK, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using hpNorm
      have hpv : p * v = q := by
        rw [mul_assoc, Quaternion.star_mul_self, hvNorm, Quaternion.coe_one, mul_one]
      rw [← hpv, map_mul]
      exact (spinGroup spinThreeForm).mul_mem hpSpin hvSpin

end

end Uniruledness.AbelianCover
