import Uniruledness.AbelianCover.UnitIntervalGridWeights
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Thickening

/-! A continuous Euclidean square is uniformly approximated by a
bilinear grid interpolation with vertices chosen from one finite set.
Boundary values that are all equal can be preserved exactly. -/

namespace Uniruledness.AbelianCover

open BigOperators Function Metric Set Topology
open scoped unitInterval

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The grid vertex at coordinate `i / n`. -/
def intervalGridVertex (n : ℕ) (i : Fin (n + 1)) : I :=
  ⟨(i.val : ℝ) / n, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)) (Nat.cast_nonneg _)⟩

private theorem intervalGridWeight_zero_right {n : ℕ} {k : Fin (n + 1)}
    (hk : 0 < k.val) : intervalGridWeight n k 0 = 0 := by
  apply intervalGridWeight_eq_zero_of_one_le
  have hc : (1 : ℝ) ≤ k.val := Nat.cast_le.mpr hk
  simpa using hc

private theorem intervalGridWeight_one_left {n : ℕ} {k : Fin (n + 1)}
    (hk : k.val < n) : intervalGridWeight n k 1 = 0 := by
  apply intervalGridWeight_eq_zero_of_one_le
  have hc : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast hk
  change 1 ≤ |(n : ℝ) * 1 - k.val|
  rw [mul_one, abs_of_nonneg (by linarith)]
  linarith

/-- The bilinear interpolation of a finite square grid, expressed
using the product of the two interval tent weights. -/
def squareGridInterpolate (n : ℕ) (v : Fin (n + 1) × Fin (n + 1) → E) (z : I × I) : E :=
  ∑ k, (intervalGridWeight n k.1 z.1 * intervalGridWeight n k.2 z.2) • v k

theorem continuous_squareGridInterpolate (n : ℕ) (v : Fin (n + 1) × Fin (n + 1) → E) :
    Continuous (squareGridInterpolate n v) := by
  apply continuous_finsetSum
  intro k _
  exact (((continuous_intervalGridWeight n k.1).comp continuous_fst).mul
    ((continuous_intervalGridWeight n k.2).comp continuous_snd)).smul continuous_const

private theorem sum_squareGridWeight {n : ℕ} (hn : 0 < n) (z : I × I) :
    ∑ k : Fin (n + 1) × Fin (n + 1), intervalGridWeight n k.1 z.1 * intervalGridWeight n k.2 z.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, sum_intervalGridWeight hn, mul_one]

/-- A weighted grid average approaches any point within the
specified error of all vertices with nonzero weights. -/
theorem norm_squareGridInterpolate_sub_le
    {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) × Fin (n + 1) → E) (z : I × I) (x : E)
    {ε : ℝ} (h : ∀ k, 0 < intervalGridWeight n k.1 z.1 * intervalGridWeight n k.2 z.2 → ‖v k - x‖ ≤ ε) :
    ‖squareGridInterpolate n v z - x‖ ≤ ε := by
  let w (k : Fin (n + 1) × Fin (n + 1)) := intervalGridWeight n k.1 z.1 * intervalGridWeight n k.2 z.2
  have hw (k : Fin (n + 1) × Fin (n + 1)) : 0 ≤ w k :=
    mul_nonneg (intervalGridWeight_nonneg n k.1 z.1) (intervalGridWeight_nonneg n k.2 z.2)
  have hSum : ∑ k, w k = 1 := sum_squareGridWeight hn z
  have hDiff : squareGridInterpolate n v z - x = ∑ k, w k • (v k - x) := by
    simp only [squareGridInterpolate, w, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_squareGridWeight hn, one_smul]
  rw [hDiff]
  calc
    ‖∑ k, w k • (v k - x)‖ ≤ ∑ k, ‖w k • (v k - x)‖ := norm_sum_le _ _
    _ ≤ ∑ k, w k * ε := Finset.sum_le_sum fun k _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw k)]
      rcases (hw k).eq_or_lt with h0 | h1
      · rw [← h0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (h k h1) (hw k)
    _ = ε := by rw [← Finset.sum_mul, hSum, one_mul]

/-- A vertex is on the outer boundary of the square grid. -/
def squareGridBoundaryVertex {n : ℕ} (k : Fin (n + 1) × Fin (n + 1)) : Prop :=
  k.1.val = 0 ∨ k.1.val = n ∨ k.2.val = 0 ∨ k.2.val = n

/-- The geometric boundary of the unit square in product coordinates. -/
def unitSquareBoundary : Set (I × I) := {z | z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1}

/-- Exact constant data on the boundary vertices gives exact
constant boundary values for the interpolated square. -/
theorem squareGridInterpolate_eq_of_boundary
    {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) × Fin (n + 1) → E) (x : E)
    (hV : ∀ k, squareGridBoundaryVertex k → v k = x)
    {z : I × I} (hz : z ∈ unitSquareBoundary) :
    squareGridInterpolate n v z = x := by
  let w (k : Fin (n + 1) × Fin (n + 1)) := intervalGridWeight n k.1 z.1 * intervalGridWeight n k.2 z.2
  have hTerms (k : Fin (n + 1) × Fin (n + 1)) : w k • v k = w k • x := by
    by_cases h : squareGridBoundaryVertex k
    · rw [hV k h]
    · have h₀ : k.1.val ≠ 0 := fun h' => h (Or.inl h')
      have h₁ : k.1.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.1.isLt) (fun h' => h (Or.inr (Or.inl h')))
      have h₂ : k.2.val ≠ 0 := fun h' => h (Or.inr (Or.inr (Or.inl h')))
      have h₃ : k.2.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2.isLt) (fun h' => h (Or.inr (Or.inr (Or.inr h'))))
      have h0 : w k = 0 := by
        rcases hz with hz | hz | hz | hz
        · simp only [w, hz, intervalGridWeight_zero_right (Nat.pos_of_ne_zero h₀), zero_mul]
        · simp only [w, hz, intervalGridWeight_one_left h₁, zero_mul]
        · simp only [w, hz, intervalGridWeight_zero_right (Nat.pos_of_ne_zero h₂), mul_zero]
        · simp only [w, hz, intervalGridWeight_one_left h₃, mul_zero]
      rw [h0, zero_smul, zero_smul]
  calc
    squareGridInterpolate n v z = ∑ k, w k • x := Finset.sum_congr rfl fun k _ => hTerms k
    _ = x := by rw [← Finset.sum_smul, show ∑ k, w k = 1 from sum_squareGridWeight hn z, one_smul]

/-- Compact Euclidean data have a finite net with arbitrarily
small approximation error. -/
theorem exists_finset_dist_lt_of_isCompact {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset E, ∀ x ∈ K, ∃ y ∈ T, dist y x < ε := by
  classical
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun y : E => ball y ε) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self hε⟩)
  refine ⟨T, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := mem_iUnion.mp (hT hx)
  obtain ⟨hyT, hxy⟩ := mem_iUnion.mp hy
  exact ⟨y, hyT, by simpa only [mem_ball, dist_comm] using hxy⟩

set_option maxHeartbeats 5200000 in
/-- All continuous squares with image in a fixed compact set can be
uniformly approximated by grids whose vertices lie in a single finite
set. A constant boundary is preserved exactly. -/
theorem exists_finite_squareGrid_approximation_for_compact_image
    {K : Set E} (hK : IsCompact K) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset E, x ∈ T ∧ ∀ (f : C(I × I, E)), range f ⊆ K →
      (∀ z ∈ unitSquareBoundary, f z = x) → ∃ n₀ : ℕ, 0 < n₀ ∧
        ∀ n : ℕ, n₀ ≤ n → ∃ v : Fin (n + 1) × Fin (n + 1) → E,
          (∀ k, v k ∈ T) ∧ (∀ k, squareGridBoundaryVertex k → v k = x) ∧
          ∀ z, ‖squareGridInterpolate n v z - f z‖ < ε := by
  classical
  obtain ⟨T, hT⟩ := exists_finset_dist_lt_of_isCompact hK (half_pos hε)
  let T' := insert x T
  refine ⟨T', Finset.mem_insert_self _ _, fun f hImage hBoundary => ?_⟩
  have hNet (z : I × I) : ∃ y ∈ T', dist y (f z) < ε / 2 := by
    obtain ⟨y, hy, hy'⟩ := hT (f z) (hImage (mem_range_self z))
    exact ⟨y, Finset.mem_insert_of_mem hy, hy'⟩
  choose w hw hwDist using hNet
  obtain ⟨δ, hδ, hUni⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
  let n₀ := max N 1
  refine ⟨n₀, zero_lt_one.trans_le (le_max_right _ _), fun n hn => ?_⟩
  have hn' : 0 < n := (zero_lt_one.trans_le (le_max_right _ _ : 1 ≤ n₀)).trans_le hn
  have hInv : (n : ℝ)⁻¹ < δ := by
    have hN' : δ⁻¹ < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr ((le_max_left _ _ : N ≤ n₀).trans hn))
    exact (inv_lt_comm₀ (Nat.cast_pos.mpr hn') hδ).2 hN'
  let z (k : Fin (n + 1) × Fin (n + 1)) := (intervalGridVertex n k.1, intervalGridVertex n k.2)
  let v (k : Fin (n + 1) × Fin (n + 1)) := if squareGridBoundaryVertex k then x else w (z k)
  have hZ (k : Fin (n + 1) × Fin (n + 1)) (hk : squareGridBoundaryVertex k) : z k ∈ unitSquareBoundary := by
    have hCast : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn')
    have h0 (j : Fin (n + 1)) (hj : j.val = 0) : intervalGridVertex n j = 0 := by
      apply Subtype.ext
      simp [intervalGridVertex, hj]
    have h1 (j : Fin (n + 1)) (hj : j.val = n) : intervalGridVertex n j = 1 := by
      apply Subtype.ext
      simp [intervalGridVertex, hj, hCast]
    rcases hk with h | h | h | h
    · exact Or.inl (h0 _ h)
    · exact Or.inr (Or.inl (h1 _ h))
    · exact Or.inr (Or.inr (Or.inl (h0 _ h)))
    · exact Or.inr (Or.inr (Or.inr (h1 _ h)))
  have hV (k : Fin (n + 1) × Fin (n + 1)) : dist (v k) (f (z k)) < ε / 2 := by
    by_cases hk : squareGridBoundaryVertex k
    · rw [hBoundary _ (hZ k hk)]
      simp [v, hk, half_pos hε]
    · simpa only [v, ite_eq_right hk] using hwDist (z k)
  refine ⟨v, fun k => ?_, fun k hk => ite_eq_left hk, fun u => ?_⟩
  · unfold v
    split_ifs
    · exact Finset.mem_insert_self _ _
    · exact hw (z k)
  · apply lt_of_le_of_lt (norm_squareGridInterpolate_sub_le hn' v u (f u) (ε := 3 * ε / 4) ?_) (by linarith)
    intro k hk
    have hp : 0 < intervalGridWeight n k.1 u.1 ∧ 0 < intervalGridWeight n k.2 u.2 :=
      (mul_pos_iff.mp hk).resolve_right (fun h => (not_lt_of_ge (intervalGridWeight_nonneg n k.1 u.1)) h.1)
    have hNear₀ := abs_sub_gridVertex_lt_inv_of_intervalGridWeight_pos hn' hp.1
    have hNear₁ := abs_sub_gridVertex_lt_inv_of_intervalGridWeight_pos hn' hp.2
    have hNear : dist u (z k) < δ := by
      change max |u.1.val - (k.1.val : ℝ) / n| |u.2.val - (k.2.val : ℝ) / n| < δ
      exact max_lt (hNear₀.trans hInv) (hNear₁.trans hInv)
    have hValue : dist (f u) (f (z k)) < ε / 4 := hUni hNear
    rw [← dist_eq_norm]
    exact (dist_triangle (v k) (f (z k)) (f u)).trans (by rw [dist_comm (f (z k)) (f u)]; linarith [hV k])

end

end Uniruledness.AbelianCover
