import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Set.Infinite

/-! Small independent shifts can separate a finite list of real
values. Only finitely many parameters on a chosen line are excluded. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set
open scoped Topology

noncomputable section

/-- In every neighborhood of the zero shift there is a coefficient
vector which makes the shifted values pairwise distinct. -/
theorem exists_small_shift_injective_values {ι : Type*} [Fintype ι]
    (f : ι → ℝ) {S : Set (ι → ℝ)} (hS : S ∈ 𝓝 (0 : ι → ℝ)) :
    ∃ a ∈ S, Injective (fun i => f i + a i) := by
  let e := Fintype.equivFin ι
  let w (i : ι) : ℝ := (e i).val
  have hw : Injective w := fun _ _ h =>
    e.injective (Fin.ext (Nat.cast_injective h))
  let B := range (fun q : ι × ι => (f q.2 - f q.1) / (w q.1 - w q.2))
  have hB : B.Finite := finite_range _
  have hPre : (fun t : ℝ => t • w) ⁻¹' S ∈ 𝓝 (0 : ℝ) := by
    have hCont : ContinuousAt (fun t : ℝ => t • w) 0 := (continuous_id.smul continuous_const).continuousAt
    exact hCont (show S ∈ 𝓝 ((0 : ℝ) • w) by simpa only [zero_smul] using hS)
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hPre
  have hInf : (Ioo (-ε) ε : Set ℝ).Infinite := Ioo_infinite (by linarith)
  obtain ⟨t, ht, htB⟩ := (hInf.sdiff hB).nonempty
  have ht' : t ∈ ball (0 : ℝ) ε := by
    rwa [Real.ball_eq_Ioo, zero_sub, zero_add]
  refine ⟨t • w, hBall ht', fun i j h => ?_⟩
  by_contra hij
  apply htB
  refine ⟨(i, j), ?_⟩
  have hne : w i - w j ≠ 0 := sub_ne_zero.mpr (hw.ne hij)
  apply (div_eq_iff hne).mpr
  change f i + t * w i = f j + t * w j at h
  linarith

end

end Uniruledness.AbelianCover
