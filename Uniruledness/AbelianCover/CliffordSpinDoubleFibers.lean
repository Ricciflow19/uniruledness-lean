import Uniruledness.AbelianCover.CliffordSpinReflectionLifts
import Uniruledness.AbelianCover.CliffordSpinScalarKernel
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Each orientation-preserving orthogonal map has exactly two
algebraic Clifford Spin lifts. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Metric Set
open scoped InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev Q := negativeInnerProductForm E

/-- Two Spin elements inducing the same action differ by a scalar
sign. -/
theorem cliffordSpin_same_euclidean_action_eq_or_neg
    (a b : spinGroup Q)
    (h : ∀ v : E, a.val * ι Q v * star a.val = b.val * ι Q v * star b.val) :
    a.val = b.val ∨ a.val = -b.val := by
  let B := stdOrthonormalBasis ℝ E
  have hNorm (i) : Q (B i) = -1 := by simp [B.norm_eq_one]
  have hOrth : Pairwise fun i j => Q.IsOrtho (B i) (B j) := by
    intro i j hij
    rw [QuadraticMap.isOrtho_def, negativeInnerProductForm_apply, negativeInnerProductForm_apply,
      negativeInnerProductForm_apply, norm_add_sq_real, B.orthonormal.inner_eq_zero hij]
    ring
  have hA : star a.val * a.val = 1 := spinGroup.star_mul_self_of_mem a.property
  have hB : star b.val * b.val = 1 := spinGroup.star_mul_self_of_mem b.property
  have hB' : b.val * star b.val = 1 := spinGroup.mul_star_self_of_mem b.property
  let c : spinGroup Q := star b * a
  have hc : c.val = star b.val * a.val := by rw [Submonoid.coe_mul, spinGroup.coe_star]
  have hComm (i) : Commute c.val (ι Q (B i)) := by
    change c.val * ι Q (B i) = ι Q (B i) * c.val
    rw [hc]
    calc
      _ = star b.val * (a.val * ι Q (B i) * star a.val) * a.val := by
        simp only [mul_assoc, hA, mul_one]
      _ = star b.val * (b.val * ι Q (B i) * star b.val) * a.val := by rw [h]
      _ = _ := by rw [← mul_assoc (star b.val) (b.val * ι Q (B i)) (star b.val)]
                  simp only [← mul_assoc, hB, one_mul]
  have hSign := cliffordSpin_eq_one_or_neg_one_of_commutes_basis Q B.toBasis hNorm hOrth c.val c.property hComm
  have hRecover : b.val * c.val = a.val := by rw [hc, ← mul_assoc, hB', one_mul]
  rcases hSign with hC | hC
  · exact Or.inl (by rw [← hRecover, hC, mul_one])
  · exact Or.inr (by rw [← hRecover, hC, mul_neg, mul_one])

/-- The two algebraic lifts of a rotation in positive dimension are
a Spin element and its negative. -/
theorem cliffordSpin_euclidean_action_exactly_two_lifts
    (u : sphere (0 : E) 1)
    (A : E ≃ₗᵢ[ℝ] E) (hA : A.toLinearMap.det = 1) :
    let lifts := {a : CliffordAlgebra Q | a ∈ spinGroup Q ∧
      ∀ v : E, a * ι Q v * star a = ι Q (A v)}
    ∃ a, a ≠ -a ∧ lifts = {a, -a} := by
  let lifts := {a : CliffordAlgebra Q | a ∈ spinGroup Q ∧
    ∀ v : E, a * ι Q v * star a = ι Q (A v)}
  obtain ⟨a, ha⟩ := cliffordSpin_lift_of_det_one A hA
  have hNeg : (-1 : CliffordAlgebra (negativeInnerProductForm E)) ∈
      spinGroup (negativeInnerProductForm E) := by
    have hu : Q (u : E) = -1 := by simp [norm_eq_of_mem_sphere u]
    have h : ι Q (u : E) * ι Q (u : E) ∈ spinGroup Q := spinGroup.mem_iff.mpr
      ⟨(pinGroup Q).mul_mem (clifford_negativeUnit_mem_pin Q _ hu) (clifford_negativeUnit_mem_pin Q _ hu),
        ι_mul_ι_mem_evenOdd_zero Q _ _⟩
    have hSquare : ι Q (u : E) * ι Q (u : E) = -(1 : CliffordAlgebra Q) := by
      rw [ι_sq_scalar, hu, map_neg, map_one]
    exact hSquare ▸ h
  have hANeg : -a.val ∈ spinGroup Q := by
    have h := (spinGroup Q).mul_mem hNeg a.property
    simpa only [neg_one_mul] using h
  have hNe : a.val ≠ -a.val := by
    intro he
    have h' : a.val = 0 := by
      have h'' : (2 : ℝ) • a.val = 0 := by rw [two_smul, add_eq_zero_iff_eq_neg]; exact he
      exact (smul_eq_zero.mp h'').resolve_left two_ne_zero
    have hUnit := spinGroup.mul_star_self_of_mem a.property
    rw [h', zero_mul] at hUnit
    exact zero_ne_one hUnit
  refine ⟨a.val, hNe, ?_⟩
  change lifts = {a.val, -a.val}
  ext x
  constructor
  · rintro ⟨hx, hxA⟩
    let b : spinGroup Q := ⟨x, hx⟩
    rcases cliffordSpin_same_euclidean_action_eq_or_neg b a (fun v => (hxA v).trans (ha v).symm) with he | he
    · exact mem_insert_iff.mpr (Or.inl he)
    · exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr he))
  · intro hx
    rcases mem_insert_iff.mp hx with rfl | hn
    · exact ⟨a.property, ha⟩
    · obtain rfl := mem_singleton_iff.mp hn
      exact ⟨hANeg, fun v => by simpa only [star_neg, neg_mul, mul_neg, neg_neg] using ha v⟩

end

end Uniruledness.AbelianCover
