import Uniruledness.AbelianCover.BoundarylessInteriorAtlas

/-! The inverse of the open interior inclusion is smooth on its image
when the interior is equipped with the boundaryless atlas. -/

namespace Uniruledness.AbelianCover

open Filter Function Set TopologicalSpace Topology
open scoped ContDiff Manifold

noncomputable section

variable {D H M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ D H) [IsManifold I ∞ M]

set_option maxHeartbeats 2300000 in
theorem boundarylessInterior_contMDiffOn_inclusion_symm
    (h : Nonempty (manifoldInteriorOpen I (M := M))) :
    letI : ChartedSpace D (manifoldInteriorOpen I (M := M)) := boundarylessInteriorChartedSpace I
    let j := (manifoldInteriorOpen I (M := M)).openPartialHomeomorphSubtypeCoe h
    ContMDiffOn I 𝓘(ℝ, D) ∞ j.symm j.target := by
  let : ChartedSpace D (manifoldInteriorOpen I (M := M)) := boundarylessInteriorChartedSpace I
  have : IsManifold 𝓘(ℝ, D) ∞ (manifoldInteriorOpen I (M := M)) := boundarylessInterior_isManifold I
  let j := (manifoldInteriorOpen I (M := M)).openPartialHomeomorphSubtypeCoe h
  change ContMDiffOn I 𝓘(ℝ, D) ∞ j.symm j.target
  intro y hy
  let p := j.symm y
  let c := boundarylessInteriorAmbientChart I p.val
  let d := interiorChart I p
  have hp : p.val = y := j.right_inv hy
  have hpC : p.val ∈ c.source :=
    (mem_boundarylessInteriorAmbientChart_source_iff I p.val p.val).mpr ⟨mem_extChartAt_source _, p.property⟩
  have hyC : y ∈ c.source := hp ▸ hpC
  have hdy : c y ∈ d.target := (boundarylessInteriorChart_target I p).symm ▸ c.map_source hyC
  have hc : ContMDiffAt I 𝓘(ℝ, D) ∞ c y :=
    contMDiffAt_extChartAt' (by rw [← hp]; exact mem_chart_source H p.val)
  have hd : ContMDiffAt 𝓘(ℝ, D) 𝓘(ℝ, D) ∞ d.symm (c y) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, D)) (n := ∞) (x := p) _ hdy).contMDiffAt
      (d.open_target.mem_nhds hdy)
  have hEq : j.symm =ᶠ[𝓝 y] d.symm ∘ c := by
    filter_upwards [c.open_source.eventually_mem hyC, j.open_target.eventually_mem hy] with z hz hzt
    have hdz : c z ∈ d.target := (boundarylessInteriorChart_target I p).symm ▸ c.map_source hz
    apply Subtype.ext
    change (j.symm z).val = (d.symm (c z)).val
    rw [boundarylessInteriorChart_symm_val I p hdz]
    exact (j.right_inv hzt).trans (c.left_inv hz).symm
  exact ((hd.comp y hc).congr_of_eventuallyEq hEq).contMDiffWithinAt

end

end Uniruledness.AbelianCover
