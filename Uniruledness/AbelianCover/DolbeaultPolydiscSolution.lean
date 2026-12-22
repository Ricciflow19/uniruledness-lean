import Uniruledness.AbelianCover.DolbeaultCoordinateProductSolution

/-!
# Local solvability of the closed Dolbeault equation on polydisks
-/

namespace Uniruledness.AbelianCover

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

universe u

private abbrev C (n : ℕ) := Fin n → ℂ

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- A smooth closed Dolbeault datum admits a potential on each
smaller concentric polydisk. The potential can preserve every
parameter direction in which its vertical coefficients are
already holomorphic. -/
theorem exists_dolbeaultSolutionOnPolydisc (n : ℕ) {P : Type u}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P] [IsScalarTower ℝ ℂ P]
    {s : Set P} (hs : IsOpen s) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (a : SmoothDolbeaultOneData (s ×ˢ ball (0 : C n) R)) :
    ∃ u : P × C n → ℂ, ContDiffOn ℝ ∞ u (s ×ˢ ball (0 : C n) r) ∧
      (∀ q ∈ s ×ˢ ball (0 : C n) r, ∀ v : C n,
        antiHolomorphicFunctionDifferential u (0, v) q = a.coeff q (0, v)) ∧
      (∀ d : P, (∀ q ∈ s ×ˢ ball (0 : C n) R, ∀ v : C n,
        antiHolomorphicFunctionDifferential (fun y => a.coeff y (0, v)) (d, 0) q = 0) →
        ∀ q ∈ s ×ˢ ball (0 : C n) r, antiHolomorphicFunctionDifferential u (d, 0) q = 0) := by
  have hEq {t : ℝ} (ht : 0 < t) :
      complexCoordinateProduct (fun _ : Fin n => ball (0 : ℂ) t) = ball (0 : C n) t := by
    ext z
    simp only [complexCoordinateProduct, mem_ofPred_eq, mem_ball_zero_iff, pi_norm_lt_iff ht]
  have hV := hEq (hr.trans hrR)
  have hU := hEq hr
  let data : SmoothDolbeaultOneData (s ×ˢ complexCoordinateProduct (fun _ : Fin n => ball (0 : ℂ) R)) :=
    a.mono (Set.prod_mono Subset.rfl hV.le)
  obtain ⟨u, hu, huEq, huPreserve⟩ := exists_dolbeaultSolutionOnCoordinateProduct n hs
    (fun _ => isOpen_ball) (fun _ => isOpen_ball) (fun _ => ball_subset_ball hrR.le)
    (fun _ => planeCoordinateCutoff_ball hr hrR) data
  refine ⟨u, ?_, ?_, ?_⟩
  · simpa only [hU] using hu
  · simpa only [hU, data, SmoothDolbeaultOneData.mono] using huEq
  · simpa only [hU, hV, data, SmoothDolbeaultOneData.mono] using huPreserve

end

end Uniruledness.AbelianCover
