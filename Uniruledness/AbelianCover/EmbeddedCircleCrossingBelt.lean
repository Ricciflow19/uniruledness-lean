import Uniruledness.AbelianCover.CircleEmbeddingFromTwoArcs

/-! Glue the central diameter to its embedded return arc. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped unitInterval

noncomputable section

variable {M : Type*} [TopologicalSpace M] [T2Space M]

set_option maxHeartbeats 8500000 in
/-- The diameter and an embedded return arc meeting only
at their common endpoints form an embedded circle with one
belt intersection. The diameter keeps its linear parametrization. -/
theorem exists_embedded_circle_crossing_belt_of_return_arc
    {r : ℝ} (hr : 0 < r) (axis g : ℝ → M) (B : Set M)
    (hAxisC : ContinuousOn axis (Icc (-r / 2) (r / 2)))
    (hAxisI : InjOn axis (Icc (-r / 2) (r / 2)))
    (hAxisB : ∀ x ∈ Icc (-r / 2) (r / 2), axis x ∈ B ↔ x = 0)
    (hReturnC : ContinuousOn g (Icc (1 / 4 : ℝ) (7 / 8)))
    (hReturnI : InjOn g (Icc (1 / 4 : ℝ) (7 / 8)))
    (hReturnB : MapsTo g (Icc (1 / 4 : ℝ) (7 / 8)) Bᶜ)
    (hLeft : g (1 / 4) = axis (r / 2)) (hRight : g (7 / 8) = axis (-r / 2))
    (hDisj : Disjoint (g '' Ioo (1 / 4 : ℝ) (7 / 8)) (axis '' Icc (-r / 2) (r / 2))) :
    ∃ loop : C(AddCircle (1 : ℝ), M), IsClosedEmbedding loop ∧
      (∀ t : I, t.val ≤ 1 / 2 → loop (unitIntervalCircle t) = axis (r * (2 * t.val - 1 / 2))) ∧
      ∀ t : I, loop (unitIntervalCircle t) ∈ B ↔ t.val = 1 / 4 := by
  let u (t : I) := r * (t.val - 1 / 2)
  let v (t : I) := (1 / 4 : ℝ) + (5 / 8 : ℝ) * t.val
  have hu (t : I) : u t ∈ Icc (-r / 2) (r / 2) :=
    ⟨by dsimp [u]; nlinarith [mul_nonneg hr.le t.property.1],
      by dsimp [u]; nlinarith [mul_nonneg hr.le (sub_nonneg.mpr t.property.2)]⟩
  have hv (t : I) : v t ∈ Icc (1 / 4) (7 / 8) := by
    dsimp [v]
    exact ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
  have huC : Continuous u := continuous_const.mul (continuous_subtype_val.sub continuous_const)
  have hvC : Continuous v := continuous_const.add (continuous_const.mul continuous_subtype_val)
  let p : Path (axis (-r / 2)) (axis (r / 2)) :=
    ⟨⟨axis ∘ u, hAxisC.comp_continuous huC hu⟩,
      congrArg axis (show u 0 = -r / 2 by change r * (0 - 1 / 2) = _; ring),
      congrArg axis (show u 1 = r / 2 by change r * (1 - 1 / 2) = _; ring)⟩
  let q : Path (axis (r / 2)) (axis (-r / 2)) :=
    ⟨⟨g ∘ v, hReturnC.comp_continuous hvC hv⟩,
      (congrArg g (show v 0 = 1 / 4 by change (1 / 4 : ℝ) + 5 / 8 * 0 = _; ring)).trans hLeft,
      (congrArg g (show v 1 = 7 / 8 by change (1 / 4 : ℝ) + 5 / 8 * 1 = _; ring)).trans hRight⟩
  have hp : Injective p := by
    intro s t he
    have h := hAxisI (hu s) (hu t) he
    change r * (s.val - 1 / 2) = r * (t.val - 1 / 2) at h
    exact Subtype.ext (sub_left_inj.mp (mul_left_cancel₀ hr.ne' h))
  have hq : Injective q := by
    intro s t he
    have h := hReturnI (hv s) (hv t) he
    apply Subtype.ext
    dsimp [v] at h
    linarith
  have hMeet (s t : I) (he : p s = q t) : (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    by_cases h0 : t = 0
    · subst t
      exact Or.inr ⟨hp (he.trans (q.source.trans p.target.symm)), rfl⟩
    · by_cases h1 : t = 1
      · subst t
        exact Or.inl ⟨hp (he.trans (q.target.trans p.source.symm)), rfl⟩
      · exfalso
        have ht0 : 0 < t.val := t.property.1.lt_of_ne fun h => h0 (Subtype.ext h.symm)
        have ht1 : t.val < 1 := t.property.2.lt_of_ne fun h => h1 (Subtype.ext h)
        have hV : v t ∈ Ioo (1 / 4) (7 / 8) := by
          dsimp [v]
          exact ⟨by linarith, by linarith⟩
        exact Set.disjoint_left.mp hDisj (mem_image_of_mem g hV) ⟨u s, hu s, he⟩
  obtain ⟨loop, hLoop, hParam⟩ := exists_closedEmbedding_circle_of_two_arcs p q hp hq hMeet
  have hEval (t : I) : loop (unitIntervalCircle t) = (p.trans q) t :=
    congrArg (fun f : C(I, M) => f t) hParam
  refine ⟨loop, hLoop, ?_, fun t => ?_⟩
  · intro t ht
    rw [hEval, Path.trans_apply, dite_eq_left ht]
    rfl
  · rw [hEval, Path.trans_apply]
    split_ifs with ht
    · let z : I := ⟨2 * t.val, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, ht⟩⟩
      change axis (u z) ∈ B ↔ t.val = 1 / 4
      rw [hAxisB _ (hu z)]
      change r * (2 * t.val - 1 / 2) = 0 ↔ t.val = 1 / 4
      rw [mul_eq_zero, or_iff_right hr.ne']
      constructor <;> intro h <;> linarith
    · have hNo : ∀ u : I, q u ∉ B := fun u => hReturnB (hv u)
      exact iff_of_false (hNo _) (fun he => ht (by linarith))

end

end Uniruledness.AbelianCover
