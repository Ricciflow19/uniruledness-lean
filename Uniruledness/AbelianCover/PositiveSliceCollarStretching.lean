import Uniruledness.AbelianCover.CollarBending
import Uniruledness.AbelianCover.SlowSmoothTransition

/-! Positive-curvature collars from slowly varying positive-curvature slices. -/

namespace Uniruledness.AbelianCover

open Matrix Set
open scoped BigOperators ContDiff

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev Radial := PUnit.{1}
private abbrev V := I → ℝ

omit [DecidableEq I] in
theorem collarCoordinateMetric_contDiffAt (h : ℝ → V (I := I) → Matrix I I ℝ)
    (n : ℕ∞ω) (z : Radial ⊕ I → ℝ)
    (hg : ∀ i j, ContDiffAt ℝ n (fun p => h p.1 p.2 i j) (collarCoordinateComponents z)) (i j : Radial ⊕ I) :
    ContDiffAt ℝ n (fun y => collarCoordinateMetric h y i j) z := by
  rcases i with ⟨⟨⟩⟩ | i <;> rcases j with ⟨⟨⟩⟩ | j
  · have h : (fun y => collarCoordinateMetric h y (.inl PUnit.unit) (.inl PUnit.unit)) = fun _ => 1 := by
      funext y
      simp [collarCoordinateMetric]
    rw [h]
    exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact (hg i j).comp z (collarCoordinateComponents (I := I)).contDiff.contDiffAt

theorem collarCoordinateMetric_isUnit_det (h : ℝ → V (I := I) → Matrix I I ℝ) (z : Radial ⊕ I → ℝ)
    (hh : IsUnit (h (collarCoordinateComponents z).1 (collarCoordinateComponents z).2).det) :
    IsUnit (collarCoordinateMetric h z).det := by
  rw [collarCoordinateMetric, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  exact hh

omit [Fintype I] [DecidableEq I] in
private theorem collarCoordinatePoint_continuous : Continuous (fun p : ℝ × V (I := I) => collarCoordinatePoint p.1 p.2) := by
  apply continuous_pi
  intro k
  rcases k with k | k
  · exact continuous_fst
  · exact (continuous_apply k).comp continuous_snd

set_option maxHeartbeats 1900000 in
private theorem collarCurvatures_uniform_bound (h : ℝ → V (I := I) → Matrix I I ℝ)
    {K : Set (V (I := I))} (hK : IsCompact K)
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun p => h p.1 p.2 i j) (t, x))
    (hDet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, IsUnit (h t x).det) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      -M ≤ coordinateScalarCurvature (collarCoordinateMetric h) (coordinateChristoffel (collarCoordinateMetric h))
        (collarCoordinatePoint t x) ∧ |(collarShapeOperator h t x).trace| ≤ M := by
  let U := Icc (0 : ℝ) 1 ×ˢ K
  let g := collarCoordinateMetric h
  let P (p : ℝ × V (I := I)) := collarCoordinatePoint p.1 p.2
  let A (p : ℝ × V (I := I)) := coordinateScalarCurvature g (coordinateChristoffel g) (P p)
  let B (p : ℝ × V (I := I)) := (collarShapeOperator h p.1 p.2).trace
  let F (p : ℝ × V (I := I)) := |A p| + |B p|
  have hF : ContinuousOn F U := by
    intro p hp
    have hg (i j : Radial ⊕ I) : ContDiffAt ℝ 2 (fun y => g y i j) (collarCoordinatePoint p.1 p.2) :=
      collarCoordinateMetric_contDiffAt h 2 _ (by simpa only [collarCoordinateComponents_point] using hh p.1 hp.1 p.2 hp.2) i j
    have hgDet : IsUnit (g (collarCoordinatePoint p.1 p.2)).det :=
      collarCoordinateMetric_isUnit_det h _ (by simpa only [collarCoordinateComponents_point] using hDet p.1 hp.1 p.2 hp.2)
    have hR : ContinuousAt (fun z => coordinateScalarCurvature g (coordinateChristoffel g) z)
        (P p) := coordinateScalarCurvature_continuousAt_of_contDiffAt g _ hg hgDet
    have hP : ContinuousAt P p := collarCoordinatePoint_continuous.continuousAt
    have hA : ContinuousAt A p := hR.comp hP
    have hB : ContinuousAt B p := by
      simp only [B, Matrix.trace, Matrix.diag_apply]
      apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 1)
      exact ContDiffAt.sum (fun i _ => collarShapeOperator_contDiffAt h p
        (hh p.1 hp.1 p.2 hp.2) (hDet p.1 hp.1 p.2 hp.2) i i)
    exact (hA.abs.add hB.abs).continuousWithinAt
  by_cases hNe : U.Nonempty
  · obtain ⟨p, _, hMax⟩ := (isCompact_Icc.prod hK).exists_isMaxOn hNe hF
    refine ⟨max 1 (F p), zero_lt_one.trans_le (le_max_left _ _), fun t ht x hx => ?_⟩
    have hBound := (hMax (show (t, x) ∈ U from ⟨ht, hx⟩)).trans (le_max_right (1 : ℝ) (F p))
    have hA : |A (t, x)| ≤ max 1 (F p) := (le_add_of_nonneg_right (abs_nonneg (B (t, x)))).trans hBound
    have hB : |B (t, x)| ≤ max 1 (F p) := (le_add_of_nonneg_left (abs_nonneg (A (t, x)))).trans hBound
    exact ⟨(neg_le_neg hA).trans (neg_abs_le _), hB⟩
  · exact ⟨1, zero_lt_one, fun t ht x hx => (hNe ⟨(t, x), ht, hx⟩).elim⟩

set_option maxHeartbeats 2400000 in
/-- Finitely many compact families of positive-curvature slices admit a
common slow interpolation, with exact product ends in each chart. -/
theorem exists_positiveScalarCurvature_slow_collar_family {Λ : Type*} [Finite Λ]
    (h : Λ → ℝ → V (I := I) → Matrix I I ℝ)
    (K : Λ → Set (V (I := I))) (hK : ∀ l, IsCompact (K l)) {δ : ℝ} (hδ : 0 < δ)
    (hSymm : ∀ l t x i j, h l t x i j = h l t x j i)
    (hh : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K l, ∀ i j, ContDiffAt ℝ 2 (fun p => h l p.1 p.2 i j) (t, x))
    (hDet : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K l, IsUnit (h l t x).det)
    (hScalar : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K l,
      δ ≤ coordinateScalarCurvature (h l t) (coordinateChristoffel (h l t)) x) :
    ∃ (T : ℝ) (τ : ℝ → ℝ), 0 < T ∧ ContDiff ℝ ∞ τ ∧
      (∀ s, τ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s, s ≤ 0 → τ s = 0) ∧ (∀ s, T ≤ s → τ s = 1) ∧
      ∀ l s x, x ∈ K l →
        let g := collarCoordinateMetric (fun t => h l (τ t))
        δ / 2 ≤ coordinateScalarCurvature g (coordinateChristoffel g) (collarCoordinatePoint s x) := by
  choose M₀ _ hUniform using fun l => collarCurvatures_uniform_bound (h l) (hK l) (hh l) (hDet l)
  obtain ⟨N, hN⟩ := (Set.finite_range M₀).bddAbove
  let M := max 1 N
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hM₀ (l : Λ) : M₀ l ≤ M := (hN (Set.mem_range_self l)).trans (le_max_right _ _)
  let η := min 1 ((δ / 2) / (δ + 3 * M))
  have hW : 0 < δ + 3 * M := by positivity
  have hη : 0 < η := lt_min zero_lt_one (div_pos (half_pos hδ) hW)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηSafe : η * (δ + 3 * M) ≤ δ / 2 := (le_div_iff₀ hW).mp (min_le_right _ _)
  obtain ⟨T, τ, hT, hτ, hRange, hInner, hOuter, hDeriv⟩ := exists_slow_smooth_transition hη
  refine ⟨T, τ, hT, hτ, hRange, hInner, hOuter, ?_⟩
  intro l s x hx
  have ht := hRange s
  obtain ⟨hC₀, hS₀⟩ := hUniform l (τ s) ht x hx
  have hC := (neg_le_neg (hM₀ l)).trans hC₀
  have hS := hS₀.trans (hM₀ l)
  let v := deriv τ s
  let a := deriv (deriv τ) s
  have hvη : |v| ≤ η := (hDeriv s).1
  have hv₁ : |v| ≤ 1 := hvη.trans hη₁
  have hvSq : v^2 ≤ η := by
    calc
      _ = |v| * |v| := by rw [← sq_abs v, pow_two]
      _ ≤ 1 * η := mul_le_mul hv₁ hvη (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have haη : |a| ≤ η := (hDeriv s).2
  have hV := mul_le_mul_of_nonneg_left hvSq (add_nonneg hδ.le hM.le)
  have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haη (by norm_num : (0 : ℝ) ≤ 2)) hM.le
  have hLower : δ / 2 ≤ v^2 * (-M) + (1 - v^2) * δ - 2 * |a| * M := by
    linarith only [hV, hA, hηSafe]
  exact hLower.trans (coordinateScalarCurvature_collar_bending_lower_bound (h l) τ s x (hSymm l)
    (hh l (τ s) ht x hx) (hDet l (τ s) ht x hx) (hτ.contDiffAt.of_le (by simp)) hv₁ hC
    (hScalar l (τ s) ht x hx) hS)

/-- A compact family of positive-curvature slices can be traversed
slowly enough to give a positive-curvature collar with exact product ends. -/
theorem exists_positiveScalarCurvature_slow_collar (h : ℝ → V (I := I) → Matrix I I ℝ)
    {K : Set (V (I := I))} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    (hSymm : ∀ t x i j, h t x i j = h t x j i)
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun p => h p.1 p.2 i j) (t, x))
    (hDet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, IsUnit (h t x).det)
    (hScalar : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      δ ≤ coordinateScalarCurvature (h t) (coordinateChristoffel (h t)) x) :
    ∃ (T : ℝ) (τ : ℝ → ℝ), 0 < T ∧ ContDiff ℝ ∞ τ ∧
      (∀ s, τ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s, s ≤ 0 → τ s = 0) ∧ (∀ s, T ≤ s → τ s = 1) ∧
      ∀ s x, x ∈ K →
        let g := collarCoordinateMetric (fun t => h (τ t))
        δ / 2 ≤ coordinateScalarCurvature g (coordinateChristoffel g) (collarCoordinatePoint s x) := by
  obtain ⟨T, τ, hT, hτ, hRange, hInner, hOuter, hPositive⟩ :=
    exists_positiveScalarCurvature_slow_collar_family (Λ := Unit) (fun _ => h) (fun _ => K)
      (fun _ => hK) hδ (fun _ => hSymm) (fun _ => hh) (fun _ => hDet) (fun _ => hScalar)
  exact ⟨T, τ, hT, hτ, hRange, hInner, hOuter, hPositive ()⟩

end

end Uniruledness.AbelianCover
