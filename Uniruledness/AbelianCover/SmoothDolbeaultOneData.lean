import Uniruledness.AbelianCover.AntiHolomorphicCoordinateCovectors
import Uniruledness.AbelianCover.DolbeaultCoordinateReduction
import Uniruledness.AbelianCover.LocalPlaneDolbeaultSolution

/-!
# Smooth closed Dolbeault data and elimination of one coordinate
-/

namespace Uniruledness.AbelianCover

open Complex Filter Metric Set
open scoped ComplexConjugate ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- Smooth conjugate-linear covectors with closed antiholomorphic
coefficient derivatives on the given open set. -/
structure SmoothDolbeaultOneData (s : Set E) where
  coeff : E → E →ₛₗ[starRingEnd ℂ] ℂ
  smooth : ∀ v, ContDiffOn ℝ ∞ (fun x => coeff x v) s
  closed : ∀ x ∈ s, DolbeaultOneClosedAt (fun y v => coeff y v) x

variable {S T : Set E}

/-- Restriction to a smaller open set preserves smoothness and closure. -/
def SmoothDolbeaultOneData.mono (a : SmoothDolbeaultOneData S) (h : T ⊆ S) :
    SmoothDolbeaultOneData T where
  coeff := a.coeff
  smooth v := (a.smooth v).mono h
  closed x hx := a.closed x (h hx)

private theorem antiDifferential_contDiffOn {f : E → ℂ} (hs : IsOpen S)
    (hf : ContDiffOn ℝ ∞ f S) (v : E) :
    ContDiffOn ℝ ∞ (antiHolomorphicFunctionDifferential f v) S := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) S := hf.fderiv_of_isOpen hs (by simp)
  exact (hD.clm_apply contDiffOn_const).add ((hD.clm_apply contDiffOn_const).const_smul I)

/-- Subtracting the differential of a smooth function gives another
smooth closed datum on the same open set. -/
def SmoothDolbeaultOneData.subDifferential (a : SmoothDolbeaultOneData S) (hs : IsOpen S)
    (u : E → ℂ) (hu : ContDiffOn ℝ ∞ u S) : SmoothDolbeaultOneData S where
  coeff x := a.coeff x - antiComplexLinearPart (fderiv ℝ u x)
  smooth v := (a.smooth v).sub (antiDifferential_contDiffOn hs hu v)
  closed x hx :=
    (a.closed x hx).sub_antiHolomorphicDifferential
      (fun v => ((a.smooth v).contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp))
      (((hu.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp))).contDiffAt (hs.mem_nhds hx))

@[simp]
theorem SmoothDolbeaultOneData.subDifferential_apply (a : SmoothDolbeaultOneData S)
    (hs : IsOpen S) (u : E → ℂ) (hu : ContDiffOn ℝ ∞ u S) (x v : E) :
    (a.subDifferential hs u hu).coeff x v =
      a.coeff x v - antiHolomorphicFunctionDifferential u v x := rfl

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedSpace ℂ P] [IsScalarTower ℝ ℂ P]

set_option maxHeartbeats 6300000 in
set_option backward.isDefEq.respectTransparency false in
/-- A compactly supported plane cutoff eliminates one coordinate of
a smooth closed Dolbeault datum on the smaller product. -/
theorem exists_smoothDolbeaultOneCoordinateReduction_of_cutoff {s : Set P} (hs : IsOpen s)
    {U V K : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (hK : IsCompact K) (hKV : K ⊆ V)
    (b : ℂ → ℝ) (hb : ContDiff ℝ ∞ b) (hOne : ∀ z ∈ U, b z = 1) (hZero : ∀ z ∉ K, b z = 0)
    (a : SmoothDolbeaultOneData (s ×ˢ V)) :
    ∃ u : P × ℂ → ℂ, ContDiffOn ℝ ∞ u (s ×ˢ univ) ∧
      (∀ q ∈ s ×ˢ U, antiHolomorphicFunctionDifferential u (0, 1) q = a.coeff q (0, 1)) ∧
      (∀ (v : P × ℂ) q, q ∈ s ×ˢ U →
        antiHolomorphicFunctionDifferential
          (fun y => a.coeff y v - antiHolomorphicFunctionDifferential u v y) (0, 1) q = 0) ∧
      (∀ v : P, (∀ q ∈ s ×ˢ V,
        antiHolomorphicFunctionDifferential (fun y => a.coeff y (0, 1)) (v, 0) q = 0) →
        ∀ q ∈ s ×ˢ univ, antiHolomorphicFunctionDifferential u (v, 0) q = 0) := by
  obtain ⟨u, hu, huEq, huPreserve⟩ :=
    exists_localPlaneDolbeaultSolution_of_cutoff hs hV hK hKV b hb hOne hZero (a.smooth (0, 1))
  refine ⟨u, hu, huEq, ?_, huPreserve⟩
  intro v q hq
  let W := s ×ˢ U
  have hW : IsOpen W := hs.prod hU
  have hSmall : W ⊆ s ×ˢ V := Set.prod_mono Subset.rfl hUV
  have huSmall : ContDiffOn ℝ ∞ u W := hu.mono (Set.prod_mono Subset.rfl (subset_univ _))
  let b := (a.mono hSmall).subDifferential hW u huSmall
  have hZero : ∀ᶠ y in 𝓝 q, b.coeff y (0, 1) = 0 := by
    filter_upwards [hW.eventually_mem hq] with y hy
    rw [show b.coeff y (0, 1) = a.coeff y (0, 1) - antiHolomorphicFunctionDifferential u (0, 1) y from rfl]
    exact sub_eq_zero.mpr (huEq y hy).symm
  exact (b.closed q hq).coefficients_antiDerivative_eq_zero hZero v

set_option maxHeartbeats 6300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Solve the disk component of a smooth closed datum on a smaller
disk. The residual datum has zero disk coefficient and all its
coefficients are holomorphic in the disk variable. -/
theorem exists_smoothDolbeaultOneCoordinateReduction {s : Set P} (hs : IsOpen s) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (a : SmoothDolbeaultOneData (s ×ˢ ball (0 : ℂ) R)) :
    ∃ u : P × ℂ → ℂ, ContDiffOn ℝ ∞ u (s ×ˢ univ) ∧
      (∀ q ∈ s ×ˢ ball (0 : ℂ) r,
        antiHolomorphicFunctionDifferential u (0, 1) q = a.coeff q (0, 1)) ∧
      (∀ (v : P × ℂ) q, q ∈ s ×ˢ ball (0 : ℂ) r →
        antiHolomorphicFunctionDifferential
          (fun y => a.coeff y v - antiHolomorphicFunctionDifferential u v y) (0, 1) q = 0) ∧
      (∀ v : P, (∀ q ∈ s ×ˢ ball (0 : ℂ) R,
        antiHolomorphicFunctionDifferential (fun y => a.coeff y (0, 1)) (v, 0) q = 0) →
        ∀ q ∈ s ×ˢ univ, antiHolomorphicFunctionDifferential u (v, 0) q = 0) := by
  let b : ContDiffBump (0 : ℂ) := ⟨r, (r + R) / 2, hr, by linarith⟩
  exact exists_smoothDolbeaultOneCoordinateReduction_of_cutoff hs isOpen_ball isOpen_ball
    (ball_subset_ball hrR.le) (isCompact_closedBall 0 b.rOut)
    (closedBall_subset_ball (show b.rOut < R by dsimp [b]; linarith))
    b b.contDiff (fun z hz => b.one_of_mem_closedBall (ball_subset_closedBall hz))
    (fun z hz => b.zero_of_le_dist (le_of_lt (lt_of_not_ge hz))) a

end

end Uniruledness.AbelianCover
