import Uniruledness.AbelianCover.FramedSurgeryCapTopology
import Uniruledness.AbelianCover.FramedTubeRadialPushOff

/-! Interior framed surgery preserves simple connectivity in the
dimensions used to modify the bordism. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped Manifold

noncomputable section

universe u

variable {E V F H W : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace W]
  [ChartedSpace H W] [T2Space W] [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
  {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (E : Type u) [NormedAddCommGroup E] := sphere (0 : E) 1

set_option maxHeartbeats 7000000 in
/-- For a simply connected ambient manifold, a surgery with a
path-connected core sphere and a simply connected cap sphere stays
simply connected. -/
theorem interiorFramedSurgery_simplyConnected
    (I : ModelWithCorners ℝ F H)
    (tube : OpenPartialHomeomorph (Sphere E × V) W)
    (hm : 0 < m) (hn : 1 < n) (p₀ : Sphere E) (q₀ : Sphere V)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (ρ : W → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b))
    (e : OpenPartialHomeomorph {x : W | a < ρ x} {y : E × Sphere V | ‖y.1‖ < b})
    (he : e.target = {y | a < ‖y.1.1‖}) :
    SimplyConnectedSpace (OpenOverlapGlue e) := by
  have hb := ha.trans (hac.trans hcb)
  have hr := hb.trans hbr
  have hCore := framedTubeCore_complement_simplyConnected (m := m) I tube hr hTube hn q₀
  have hD := framedTubeCore_complement_eq_radialPositive tube hb ρ hRadius hBelow
  let : SimplyConnectedSpace {x : W | 0 < ρ x} := hD ▸ hCore
  let hPush := framedTube_radialExterior_homotopyEquiv tube ha hac hcb hbr hTube ρ hρ hRadius hBelow
  let : SimplyConnectedSpace {x : W | a < ρ x} := hPush.simplyConnectedSpace
  let : SimplyConnectedSpace {y : E × Sphere V | ‖y.1‖ < b} :=
    framedSurgeryCap_simplyConnected hn q₀ hb
  have hRankE : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, Fact.out (p := Module.finrank ℝ E = m + 1)]
    exact_mod_cast (show 1 < m + 1 by omega)
  have hRankV : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank, Fact.out (p := Module.finrank ℝ V = n + 1)]
    exact_mod_cast (show 1 < n + 1 by omega)
  have hTarget : IsPathConnected e.target :=
    he.symm ▸ framedSurgeryCap_overlap_isPathConnected hRankE hRankV p₀ ha (hac.trans hcb)
  have hSource : IsPathConnected e.source := by
    rw [isPathConnected_iff_pathConnectedSpace] at hTarget ⊢
    exact e.toHomeomorphSourceTarget.symm.pathConnectedSpace
  exact openOverlapGlue_simplyConnected_of_simplyConnected_pieces e hSource

end

end Uniruledness.AbelianCover
