import Uniruledness.AbelianCover.CliffordSpinUnitWords

/-! The Euclidean Spin action preserves orientation and every Spin
element has a bounded unit-word factorization up to sign. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Metric Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev Q := negativeInnerProductForm E
private abbrev Sphere := sphere (0 : E) 1

private theorem cliffordSpin_exists_oriented_isometry (a : spinGroup Q) :
    ∃ A : E ≃ₗᵢ[ℝ] E, A.toLinearMap.det = 1 ∧
      ∀ x : E, a.val * ι Q x * star a.val = ι Q (A x) := by
  obtain ⟨l, hEven, hVal⟩ := cliffordSpin_exists_even_unitWord a
  obtain ⟨b, hWord, hB⟩ := euclideanUnitReflection_list_spin_lift l hEven
  let A := (l.map euclideanUnitReflection).prod
  have hDet : A.toLinearMap.det = 1 :=
    (euclideanUnitReflection_prod_det l).trans hEven.neg_one_pow
  have hEq : b.val = cliffordUnitWord l := hWord
  refine ⟨A, hDet, fun x => ?_⟩
  rcases hVal with ha | ha
  · exact (ha.trans hEq.symm).symm ▸ hB x
  · rw [ha, ← hEq]
    simpa only [star_neg, neg_mul, mul_neg, neg_neg] using hB x

/-- The linear action of the Euclidean Spin group has determinant one. -/
theorem cliffordSpin_euclidean_action_det_one
    (hι : Function.Injective (ι (negativeInnerProductForm E))) (a : spinGroup Q) :
    (cliffordSpinLinearAction Q hι a).det = 1 := by
  obtain ⟨A, hDet, hA⟩ := cliffordSpin_exists_oriented_isometry a
  have hEq : cliffordSpinLinearAction Q hι a = A.toLinearMap := by
    ext v
    apply hι
    rw [cliffordSpinLinearAction_ι]
    exact hA v
  rw [hEq, hDet]

/-- A Spin element is, up to sign, a product of at most as many unit
vectors as the dimension of the vector space. -/
theorem cliffordSpin_exists_bounded_even_unitWord (a : spinGroup Q) :
    ∃ l : List (Sphere (E := E)), l.length ≤ Module.finrank ℝ E ∧ Even l.length ∧
      (a.val = cliffordUnitWord l ∨ a.val = -cliffordUnitWord l) := by
  obtain ⟨A, hDet, hA⟩ := cliffordSpin_exists_oriented_isometry a
  obtain ⟨l, hLen, hEven, hFactor⟩ := exists_even_unitReflection_factorization A hDet
  obtain ⟨b, hbWord, hb⟩ := euclideanUnitReflection_list_spin_lift l hEven
  have hEq : b.val = cliffordUnitWord l := hbWord
  have hSame (v : E) : a.val * ι Q v * star a.val = b.val * ι Q v * star b.val := by
    rw [hA, hb, ← hFactor]
  exact ⟨l, hLen, hEven, hEq ▸ cliffordSpin_same_euclidean_action_eq_or_neg a b hSame⟩

end

end Uniruledness.AbelianCover
