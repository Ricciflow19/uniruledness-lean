import Uniruledness.AbelianCover.CoordinateCollarReflection
import Uniruledness.AbelianCover.CoordinateGeodesicSurgeryCollar
import Uniruledness.AbelianCover.LocalThinTubeStraightening

/-! Gluing the geodesic bend to the reflected straightening collar. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

private abbrev V := J → ℝ
private abbrev Indices := PUnit.{1} ⊕ J
private abbrev Collar := Indices (J := J) → ℝ

/-- Glue the bend to the reflected straightening inside their common cylinder. -/
def coordinateSurgeryCollarMetric
    (G : ℝ → V (J := J) → Matrix J J ℝ) (P : V (J := J) → Matrix J J ℝ) (r₀ : ℝ) (r τ : ℝ → ℝ) :
    Collar (J := J) → Matrix (Indices (J := J)) (Indices (J := J)) ℝ :=
  coordinateMetricGlue {z | r₀ / 2 < (collarCoordinateComponents z).1}
    (collarCoordinateMetric (fun t => G (r t)))
    (collarCoordinateMetric (fun t x => (1 - τ (-t)) • G r₀ x + τ (-t) • P x))

set_option maxHeartbeats 1700000 in
/-- The bend and the reflected straightening glue through their common
cylinder. The glued metric has positive scalar curvature, the prescribed
outer germ and an exact product cylinder on the inside. -/
theorem coordinateSurgeryCollarMetric_positiveSmooth
    (G : ℝ → V (J := J) → Matrix J J ℝ) (P : V (J := J) → Matrix J J ℝ) (x₀ : V (J := J))
    (g : Collar (J := J) → Matrix (Indices (J := J)) (Indices (J := J)) ℝ)
    (S r₀ T : ℝ) (r τ : ℝ → ℝ) (h₀ : 0 < r₀) (hS : r₀ < S) (hT : 0 < T)
    (hInner : ∀ s ≤ r₀, r s = r₀) (hτInner : ∀ t ≤ 0, τ t = 0) (hτOuter : ∀ t ≥ T, τ t = 1)
    (hG : ∀ᶠ x in 𝓝 x₀, ∀ i j, G r₀ x i j = G r₀ x j i)
    (hP : ∀ᶠ x in 𝓝 x₀, ∀ i j, P x i j = P x j i)
    (hBend : ∀ s < 2 * S, positiveSmoothCoordinateMetricAt
      (collarCoordinateMetric (fun t => G (r t))) (collarCoordinatePoint s x₀))
    (hOuter : ∀ s ∈ Ioo S (2 * S), (collarCoordinateMetric (fun t => G (r t))) =ᶠ[𝓝 (collarCoordinatePoint s x₀)]
      coordinateMetricPullback g (coordinateCollarRadialShift (r S - S)))
    (hStraight : ∀ t, positiveSmoothCoordinateMetricAt
      (collarCoordinateMetric (fun s x => (1 - τ s) • G r₀ x + τ s • P x)) (collarCoordinatePoint t x₀)) :
    let H := coordinateSurgeryCollarMetric G P r₀ r τ;
      (∀ s < 2 * S, positiveSmoothCoordinateMetricAt H (collarCoordinatePoint s x₀)) ∧
      (∀ s ∈ Ioo S (2 * S), H =ᶠ[𝓝 (collarCoordinatePoint s x₀)]
        coordinateMetricPullback g (coordinateCollarRadialShift (r S - S))) ∧
      ∀ s < -T, H =ᶠ[𝓝 (collarCoordinatePoint s x₀)] collarCoordinateMetric (fun _ => P) := by
  classical
  let B := collarCoordinateMetric (fun t => G (r t))
  let A := collarCoordinateMetric (fun t x => (1 - τ (-t)) • G r₀ x + τ (-t) • P x)
  let C := collarCoordinateComponents (I := J)
  let Z (s : ℝ) := collarCoordinatePoint s x₀
  let c := r₀ / 2
  let U : Set (Collar (J := J)) := {z | c < (C z).1}
  let H := coordinateMetricGlue U B A
  have hc : 0 < c := half_pos h₀
  have hcr : c < r₀ := half_lt_self h₀
  have hC (s : ℝ) : C (Z s) = (s, x₀) := collarCoordinateComponents_point s x₀
  have hAbove (s : ℝ) (hs : c < s) : H =ᶠ[𝓝 (Z s)] B := by
    have hNear := (C.continuous.continuousAt.fst (x := Z s)).eventually
      (isOpen_Ioi.eventually_mem (show (C (Z s)).1 ∈ Ioi c from by rw [hC]; exact hs))
    filter_upwards [hNear] with y hy
    exact if_pos hy
  have hMatch (z : Collar (J := J)) (hz₀ : 0 < (C z).1) (hz₁ : (C z).1 ≤ r₀) : B z = A z := by
    have hτ := hτInner (-(C z).1) (neg_nonpos.mpr hz₀.le)
    simp only [A, B, collarCoordinateMetric, hInner _ hz₁, hτ, sub_zero, one_smul, zero_smul, add_zero, C]
  have hBelow (s : ℝ) (hs : s ≤ c) : H =ᶠ[𝓝 (Z s)] A := by
    have hNear := (C.continuous.continuousAt.fst (x := Z s)).eventually
      (isOpen_Iio.eventually_mem (show (C (Z s)).1 ∈ Iio r₀ from by rw [hC]; exact hs.trans_lt hcr))
    filter_upwards [hNear] with y hy
    by_cases hUy : y ∈ U
    · change c < (C y).1 at hUy
      exact (if_pos hUy).trans (hMatch y (hc.trans hUy) (le_of_lt hy))
    · exact if_neg hUy
  have hAPos (s : ℝ) : positiveSmoothCoordinateMetricAt A (Z s) := by
    apply coordinateCollarReflection_positiveSmoothAt (fun t x => (1 - τ t) • G r₀ x + τ t • P x) s x₀
      (hStraight (-s))
    have hNear : Tendsto (fun z => (C z).2) (𝓝 (Z (-s))) (𝓝 x₀) := by
      simpa only [hC] using C.continuous.continuousAt.snd.tendsto (x := Z (-s))
    filter_upwards [hNear.eventually hG, hNear.eventually hP] with z hzG hzP
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · cases i
      cases j
      rfl
    · rfl
    · rfl
    · simp only [collarCoordinateMetric, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply]
      rw [show G r₀ (collarCoordinateComponents z).2 i j = _ from hzG i j,
        show P (collarCoordinateComponents z).2 i j = _ from hzP i j]
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    by_cases h : c < s
    · exact (positiveSmoothCoordinateMetricAt_congr (hAbove s h)).mpr (hBend s hs)
    · exact (positiveSmoothCoordinateMetricAt_congr (hBelow s (le_of_not_gt h))).mpr (hAPos s)
  · intro s hs
    exact (hAbove s (hcr.trans (hS.trans hs.1))).trans (hOuter s hs)
  · intro s hs
    apply (hBelow s (by linarith)).trans
    have hNear := (C.continuous.continuousAt.fst (x := Z s)).eventually
      (isOpen_Iio.eventually_mem (show (C (Z s)).1 ∈ Iio (-T) from by rw [hC]; exact hs))
    filter_upwards [hNear] with y hy
    have hτ := hτOuter (-(C y).1) (by linarith [show (C y).1 < -T from hy])
    simp only [A, collarCoordinateMetric, ← show C = collarCoordinateComponents (I := J) from rfl,
      hτ, sub_self, zero_smul, one_smul, zero_add]

/-- Existence form of the positive smooth glued surgery collar. -/
theorem exists_coordinateSurgeryCollar_glue_straightening
    (G : ℝ → V (J := J) → Matrix J J ℝ) (P : V (J := J) → Matrix J J ℝ) (x₀ : V (J := J))
    (g : Collar (J := J) → Matrix (Indices (J := J)) (Indices (J := J)) ℝ)
    (S r₀ T : ℝ) (r τ : ℝ → ℝ) (h₀ : 0 < r₀) (hS : r₀ < S) (hT : 0 < T)
    (hInner : ∀ s ≤ r₀, r s = r₀) (hτInner : ∀ t ≤ 0, τ t = 0) (hτOuter : ∀ t ≥ T, τ t = 1)
    (hG : ∀ᶠ x in 𝓝 x₀, ∀ i j, G r₀ x i j = G r₀ x j i)
    (hP : ∀ᶠ x in 𝓝 x₀, ∀ i j, P x i j = P x j i)
    (hBend : ∀ s < 2 * S, positiveSmoothCoordinateMetricAt
      (collarCoordinateMetric (fun t => G (r t))) (collarCoordinatePoint s x₀))
    (hOuter : ∀ s ∈ Ioo S (2 * S), (collarCoordinateMetric (fun t => G (r t))) =ᶠ[𝓝 (collarCoordinatePoint s x₀)]
      coordinateMetricPullback g (coordinateCollarRadialShift (r S - S)))
    (hStraight : ∀ t, positiveSmoothCoordinateMetricAt
      (collarCoordinateMetric (fun s x => (1 - τ s) • G r₀ x + τ s • P x)) (collarCoordinatePoint t x₀)) :
    ∃ H : Collar (J := J) → Matrix (Indices (J := J)) (Indices (J := J)) ℝ,
      (∀ s < 2 * S, positiveSmoothCoordinateMetricAt H (collarCoordinatePoint s x₀)) ∧
      (∀ s ∈ Ioo S (2 * S), H =ᶠ[𝓝 (collarCoordinatePoint s x₀)]
        coordinateMetricPullback g (coordinateCollarRadialShift (r S - S))) ∧
      ∀ s < -T, H =ᶠ[𝓝 (collarCoordinatePoint s x₀)] collarCoordinateMetric (fun _ => P) :=
  ⟨coordinateSurgeryCollarMetric G P r₀ r τ,
    coordinateSurgeryCollarMetric_positiveSmooth G P x₀ g S r₀ T r τ h₀ hS hT hInner hτInner hτOuter
      hG hP hBend hOuter hStraight⟩

end

end Uniruledness.AbelianCover
