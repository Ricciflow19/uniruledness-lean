import Uniruledness.AbelianCover.DisjointFramedCircleTubes

/-! A smooth open tube chart in a boundaryless manifold determines
the embedded circle and its normal framing. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)

variable {M : Type} [TopologicalSpace M] {d r : ℕ} [ChartedSpace (Euc d) M]

/-- The framed tube with core given by the zero section of the
prescribed smooth open coordinates. -/
def FramedInteriorCircleTube.of_euclidean_openCoordinates
    (T : OpenPartialHomeomorph (Circle × Euc r) M) {b : ℝ} (hb : 0 < b)
    (hSource : T.source = univ ×ˢ ball (0 : Euc r) b)
    (hT : ContMDiffOn ((𝓡 1).prod (J (Euc r))) (J (Euc d)) ∞ T T.source)
    (hTi : ContMDiffOn (J (Euc d)) ((𝓡 1).prod (J (Euc r))) ∞ T.symm T.target) :
    FramedInteriorCircleTube (J (Euc d)) M r where
  core := ⟨fun p => T (p, 0), T.continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const) (by
      intro p
      rw [hSource]
      exact ⟨mem_univ _, mem_ball_self hb⟩)⟩
  radius := b
  radius_pos := hb
  tube := T
  tube_source := hSource
  tube_core := fun _ => rfl
  interior := by
    intro x _
    change (extChartAt 𝓘(ℝ, Euc d) x x) ∈ _root_.interior (range 𝓘(ℝ, Euc d))
    simp
  smooth := hT
  inv_smooth := hTi

end

end Uniruledness.AbelianCover
