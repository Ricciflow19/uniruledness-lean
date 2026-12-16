import Uniruledness.AbelianCover.OrientedHalfSpaceCapGluing
import Uniruledness.AbelianCover.FramedSurgeryCapGlobalChart
import Uniruledness.AbelianCover.InteriorFramedSurgeryBoundary
import Uniruledness.AbelianCover.FramedSurgeryCapTopology
import Uniruledness.AbelianCover.PositiveJacobianInterior
import Uniruledness.AbelianCover.HalfSpaceInteriorSurgery

/-! The orientation of the exterior extends over a framed interior
surgery whose attaching and cap spheres are connected. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

variable {W E V : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m n : ℕ} [Fact (finrank ℝ E = m + 1)] [Fact (finrank ℝ V = n + 1)]

private abbrev Sphere (F : Type) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev A (m n : ℕ) := 𝓡∂ (m + n + 1)
private abbrev capOpen (b : ℝ) : Opens (E × Sphere V) :=
  ⟨{x | ‖x.1‖ < b}, isOpen_lt continuous_fst.norm continuous_const⟩

variable [ChartedSpace (EuclideanHalfSpace (m + n + 1)) W] [IsManifold (A m n) ∞ W]

set_option maxHeartbeats 9100000 in
set_option synthInstance.maxHeartbeats 240000 in
/-- Interior framed surgery extends the given positive atlas, leaves
the boundary diffeomorphically identified in the retained piece,
and retains the exact radial gluing data. -/
theorem exists_oriented_halfSpaceInteriorFramedSurgery_with_radial_data
    (hm : 0 < m) (hn : 0 < n) (hOrient : PositiveJacobianAtlas (A m n) W)
    (p₀ : Sphere E) (q₀ : Sphere V) (tube : OpenPartialHomeomorph (Sphere E × V) W)
    (hTube : ContMDiffOn ((𝓡 m).prod 𝓘(ℝ, V)) (A m n) ∞ tube tube.source)
    (hTubeInv : ContMDiffOn (A m n) ((𝓡 m).prod 𝓘(ℝ, V)) ∞ tube.symm tube.target)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hSource : tube.source = univ ×ˢ ball (0 : V) r) :
    let I := A m n
    let B := halfSpaceLinearBoundaryCoordinates (m + n)
    ∃ (ρ : W → ℝ) (hρ : Continuous ρ),
      let U : Opens W := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
      let K := capOpen (E := E) (V := V) b
      ∃ e : OpenPartialHomeomorph U K,
        e.source = {x | ρ x.1 < b} ∧ e.target = {y | a < ‖y.1.1‖} ∧
        (∀ x ∈ e.source, let z := tube.symm x.1;
          (e x).1.1 = ρ x.1 • (z.1 : E) ∧ ((e x).1.2 : V) = (ρ x.1)⁻¹ • z.2) ∧
        (∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖) ∧
        ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b) ∧
        (∀ x ∈ e.source, ρ x.1 = ‖(e x).1.1‖) ∧
        ∃ chart : ChartedSpace (EuclideanHalfSpace (m + n + 1)) K,
          letI := chart
          letI := openOverlapChartedSpace (E := EuclideanHalfSpace (m + n + 1)) e
          IsLocalDiffeomorph I I ∞ (openOverlapGlueInl e) ∧
          CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
          PositiveJacobianAtlas I (OpenOverlapGlue e) ∧
          ∃ hMan : IsManifold I ∞ (OpenOverlapGlue e),
            letI := hMan
            letI := linearBoundaryChartedSpace I B (M := W)
            letI := linearBoundaryChartedSpace I B (M := OpenOverlapGlue e)
            ∃ D : I.boundary W ≃ₘ^∞⟮𝓘(ℝ, Fin (m + n) → ℝ), 𝓘(ℝ, Fin (m + n) → ℝ)⟯
                I.boundary (OpenOverlapGlue e),
              ∀ x : I.boundary W, ∃ y : U, y.1 = x.1 ∧ (D x).1 = openOverlapGlueInl e y := by
  let I := A m n
  let B := halfSpaceLinearBoundaryCoordinates (m + n)
  let K := capOpen (E := E) (V := V) b
  let J := (𝓘(ℝ, E)).prod (𝓡 n)
  obtain ⟨ρ, hρ, e, hRadius, hES, hET, hOverlap, hSwap, _, he, hei, hCompact, hT2, hBelow⟩ :=
    exists_framedSurgery_compactHausdorff_with_cutoff I (m := m) (n := n) p₀ q₀ tube hTube hTubeInv
      ha hac hcb hbr hSource
  let U : Opens W := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
  have hRankE : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, Fact.out (p := Module.finrank ℝ E = m + 1)]
    exact_mod_cast (show 1 < m + 1 by omega)
  have hRankV : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank, Fact.out (p := Module.finrank ℝ V = n + 1)]
    exact_mod_cast (show 1 < n + 1 by omega)
  have hTarget : IsPathConnected e.target :=
    hET.symm ▸ framedSurgeryCap_overlap_isPathConnected hRankE hRankV p₀ ha (hac.trans hcb)
  have hPath : IsPathConnected e.source := by
    rw [isPathConnected_iff_pathConnectedSpace] at hTarget ⊢
    exact e.toHomeomorphSourceTarget.symm.pathConnectedSpace
  obtain ⟨C, hC, hInt⟩ := exists_halfSpace_surgeryCap_global_chart (E := E) (m := m) (n := n)
    q₀ (ha.trans (hac.trans hcb))
  obtain ⟨T, hT, hTI, hMan, hPos⟩ := exists_positive_halfSpace_cap_gluing_atlas
    (by omega : 1 < m + n + 1) (positiveJacobianAtlas_opens_withCorners I hOrient U)
    C hC hInt e hPath.isConnected he hei
  obtain ⟨hFrom, hTo⟩ := fullSourceChartedSpace_contMDiff_id I T hT
  let chart := fullSourceChartedSpace T.toOpenPartialHomeomorph hT
  let := chart
  let : IsManifold I ∞ K := fullSourceChartedSpace_isManifold I T.toOpenPartialHomeomorph hT
  have he' : ContMDiffOn I I ∞ e e.source := hFrom.comp_contMDiffOn he
  have hei' : ContMDiffOn I I ∞ e.symm e.target := hei.comp hTo.contMDiffOn (fun _ h => h)
  have hKi : ∀ y : K, I.IsInteriorPoint y := by
    apply fullSourceChartedSpace_isInteriorPoint I T.toOpenPartialHomeomorph hT
    exact fun _ hy => halfSpace_positive_mem_interior (hTI hy)
  let := openOverlapChartedSpace (E := EuclideanHalfSpace (m + n + 1)) e
  let : IsManifold I ∞ (OpenOverlapGlue e) := hMan
  have hU : I.boundary W ⊆ U := by
    intro x hx
    change a < ρ x
    by_contra! h
    have hx' : x ∈ ρ ⁻¹' Iio b := h.trans_lt (hac.trans hcb)
    rw [hBelow] at hx'
    obtain ⟨z, hz, rfl⟩ := hx'
    have hIn : z ∈ tube.source := by
      rw [hSource]
      exact ⟨hz.1, ball_subset_ball hbr.le hz.2⟩
    exact (I.isBoundaryPoint_iff_not_isInteriorPoint _).mp hx
      (framedTube_target_subset_manifoldInterior I tube hTube hTubeInv (tube.map_source hIn))
  let := linearBoundaryChartedSpace I B (M := W)
  let := linearBoundaryChartedSpace I B (M := U)
  let := linearBoundaryChartedSpace I B (M := OpenOverlapGlue e)
  obtain ⟨D₀, hD₀⟩ := exists_openSubset_boundaryHomeomorph_of_contains_boundary I U hU
  let V₀ := linearBoundaryDiffeomorph B B (isLocalDiffeomorph_opensInclusion (I := I) U) D₀.symm
    (fun x => (hD₀ (D₀.symm x)).symm.trans
      (congrArg (fun y : I.boundary U => (y.1 : W)) (D₀.apply_symm_apply x)))
  obtain ⟨D₁, hD₁⟩ := exists_openOverlapGlue_boundaryDiffeomorph_of_interiorRight I B e he' hei' hKi
  have hL : IsLocalDiffeomorph I I ∞ (openOverlapGlueInl e) :=
    isLocalDiffeomorph_of_lifted_charts_withCorners I (openOverlapGlueInl_isOpenEmbedding e)
      (fun c hc => Or.inl ⟨c, hc, rfl⟩)
  refine ⟨ρ, hρ, e, hES, hET, hSwap, hRadius, hBelow, hOverlap, chart, hL, hCompact, hT2, hPos, hMan,
    V₀.symm.trans D₁, ?_⟩
  intro x
  exact ⟨(D₀ x).1, hD₀ x, hD₁ (D₀ x)⟩

/-- The surgery can use the usual cap atlas on an arbitrary filling,
and uses an orientation-compatible cap atlas on an oriented filling. -/
theorem exists_halfSpaceInteriorFramedSurgery_preserving_orientation
    (hm : 0 < m) (hn : 0 < n)
    (p₀ : Sphere E) (q₀ : Sphere V) (tube : OpenPartialHomeomorph (Sphere E × V) W)
    (hTube : ContMDiffOn ((𝓡 m).prod 𝓘(ℝ, V)) (A m n) ∞ tube tube.source)
    (hTubeInv : ContMDiffOn (A m n) ((𝓡 m).prod 𝓘(ℝ, V)) ∞ tube.symm tube.target)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hSource : tube.source = univ ×ˢ ball (0 : V) r) :
    let I := A m n
    let B := halfSpaceLinearBoundaryCoordinates (m + n)
    ∃ (ρ : W → ℝ) (hρ : Continuous ρ),
      let U : Opens W := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
      let K := capOpen (E := E) (V := V) b
      ∃ e : OpenPartialHomeomorph U K,
        e.source = {x | ρ x.1 < b} ∧ e.target = {y | a < ‖y.1.1‖} ∧
        (∀ x ∈ e.source, let z := tube.symm x.1;
          (e x).1.1 = ρ x.1 • (z.1 : E) ∧ ((e x).1.2 : V) = (ρ x.1)⁻¹ • z.2) ∧
        (∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖) ∧
        ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b) ∧
        (∀ x ∈ e.source, ρ x.1 = ‖(e x).1.1‖) ∧
        ∃ chart : ChartedSpace (EuclideanHalfSpace (m + n + 1)) K,
          letI := chart
          letI := openOverlapChartedSpace (E := EuclideanHalfSpace (m + n + 1)) e
          IsLocalDiffeomorph I I ∞ (openOverlapGlueInl e) ∧
          CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
          (PositiveJacobianAtlas I W → PositiveJacobianAtlas I (OpenOverlapGlue e)) ∧
          ∃ hMan : IsManifold I ∞ (OpenOverlapGlue e),
            letI := hMan
            letI := linearBoundaryChartedSpace I B (M := W)
            letI := linearBoundaryChartedSpace I B (M := OpenOverlapGlue e)
            ∃ D : I.boundary W ≃ₘ^∞⟮𝓘(ℝ, Fin (m + n) → ℝ), 𝓘(ℝ, Fin (m + n) → ℝ)⟯
                I.boundary (OpenOverlapGlue e),
              ∀ x : I.boundary W, ∃ y : U, y.1 = x.1 ∧ (D x).1 = openOverlapGlueInl e y := by
  by_cases h : PositiveJacobianAtlas (A m n) W
  · obtain ⟨ρ, hρ, e, hES, hET, hSwap, hRad, hBelow, hOverlap, cap, hL, hC, hT, hPos, hMan, D, hD⟩ :=
      exists_oriented_halfSpaceInteriorFramedSurgery_with_radial_data hm hn h p₀ q₀ tube
        hTube hTubeInv ha hac hcb hbr hSource
    exact ⟨ρ, hρ, e, hES, hET, hSwap, hRad, hBelow, hOverlap, cap, hL, hC, hT, fun _ => hPos, hMan, D, hD⟩
  · obtain ⟨ρ, hρ, e, hES, hET, hSwap, hRad, hBelow, hOverlap, hL, hC, hT, hMan, D, hD⟩ :=
      exists_halfSpaceInteriorFramedSurgery_with_radial_data p₀ q₀ tube hTube hTubeInv
        ha hac hcb hbr hSource
    let chart := halfSpaceCapChart (E := E) (V := V) (m := m) (n := n) b
    exact ⟨ρ, hρ, e, hES, hET, hSwap, hRad, hBelow, hOverlap, chart, hL, hC, hT,
      fun hp => (h hp).elim, hMan, D, hD⟩

end

end Uniruledness.AbelianCover
