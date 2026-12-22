import Uniruledness.AbelianCover.OpenOverlapBoundary
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph
import Uniruledness.AbelianCover.FramedSurgeryCompactGluing

/-! Framed surgery in the interior of a compact manifold preserves its
boundary. -/

namespace Uniruledness.AbelianCover

open Function Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold Topology

noncomputable section

universe u

variable {A H W E V : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace H] [Nonempty H]
  [TopologicalSpace W] [ChartedSpace H W] [CompactSpace W] [T2Space W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]
  (I : ModelWithCorners ℝ A H) [IsManifold I ∞ W]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1

private abbrev capOpen (b : ℝ) : Opens (E × Sphere V) :=
  ⟨{x | ‖x.1‖ < b}, isOpen_lt continuous_fst.norm continuous_const⟩

omit [Nonempty H] [CompactSpace W] [T2Space W] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ V] [IsManifold I ∞ W] in
/-- A smooth tube with a boundaryless source lies in the interior of
the ambient manifold with corners. -/
theorem framedTube_target_subset_manifoldInterior
    (tube : OpenPartialHomeomorph (Sphere E × V) W)
    (hTube : ContMDiffOn ((𝓡 m).prod 𝓘(ℝ, V)) I ∞ tube tube.source)
    (hTubeInv : ContMDiffOn I ((𝓡 m).prod 𝓘(ℝ, V)) ∞ tube.symm tube.target) :
    tube.target ⊆ I.interior W := by
  intro x hx
  let D : PartialDiffeomorph ((𝓡 m).prod 𝓘(ℝ, V)) I (Sphere E × V) W ∞ :=
    { toPartialEquiv := tube.toPartialEquiv
      open_source := tube.open_source
      open_target := tube.open_target
      contMDiffOn_toFun := hTube
      contMDiffOn_invFun := hTubeInv }
  have hLoc := D.isLocalDiffeomorphAt _ _ _ (tube.map_target hx)
  have h := (hLoc.isInteriorPoint_iff (by simp)).mp
    (BoundarylessManifold.isInteriorPoint (I := (𝓡 m).prod 𝓘(ℝ, V)) (x := tube.symm x))
  change I.IsInteriorPoint (tube (tube.symm x)) at h
  rwa [tube.right_inv hx] at h

omit [Nonempty H] [CompactSpace W] [T2Space W] [IsManifold I ∞ W] in
/-- An open subset containing the boundary has the same boundary via
the inclusion. -/
theorem exists_openSubset_boundaryHomeomorph_of_contains_boundary
    (U : Opens W) (hU : I.boundary W ⊆ U) :
    ∃ D : I.boundary W ≃ₜ I.boundary U, ∀ x : I.boundary W, ((D x).1 : W) = x.1 := by
  let f (x : I.boundary W) : I.boundary U := by
    let y : U := ⟨x.1, hU x.2⟩
    exact ⟨y, ((isLocalDiffeomorph_opensInclusion (I := I) U y).isBoundaryPoint_iff (by simp)).mpr x.2⟩
  have hf (x : I.boundary W) : ((f x).1 : W) = x.1 := rfl
  have hEmb : IsEmbedding f :=
    (IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)).mp IsEmbedding.subtypeVal
  have hSurj : Surjective f := by
    intro z
    have hz := ((isLocalDiffeomorph_opensInclusion (I := I) U z.1).isBoundaryPoint_iff (by simp)).mp z.2
    exact ⟨⟨z.1.1, hz⟩, Subtype.ext (Subtype.ext rfl)⟩
  exact ⟨hEmb.toHomeomorphOfSurjective hSurj, hf⟩

set_option maxHeartbeats 6300000 in
set_option synthInstance.maxHeartbeats 230000 in
/-- Cutting out an interior framed disk and attaching the surgery cap
gives a compact Hausdorff smooth gluing diffeomorphic along the boundary. The
cap is expressed in an atlas for the common model with corners. -/
theorem exists_interiorFramedSurgery_preserves_boundary_with_radial_data
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : LinearBoundaryCoordinates I F)
    (p₀ : Sphere E) (q₀ : Sphere V) (tube : OpenPartialHomeomorph (Sphere E × V) W)
    (hTube : ContMDiffOn ((𝓡 m).prod 𝓘(ℝ, V)) I ∞ tube tube.source)
    (hTubeInv : ContMDiffOn I ((𝓡 m).prod 𝓘(ℝ, V)) ∞ tube.symm tube.target)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hSource : tube.source = univ ×ˢ ball (0 : V) r)
    (capChart : ChartedSpace H (capOpen (E := E) (V := V) b)) :
    let K := capOpen (E := E) (V := V) b
    letI := capChart
    ∀ (_ : IsManifold I ∞ K)
      (_ : ContMDiff ((𝓘(ℝ, E)).prod (𝓡 n)) I ∞ (id : K → K))
      (_ : ContMDiff I ((𝓘(ℝ, E)).prod (𝓡 n)) ∞ (id : K → K))
      (_ : ∀ y : K, I.IsInteriorPoint y),
      ∃ (ρ : W → ℝ) (hρ : Continuous ρ),
        let U : Opens W := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
        ∃ e : OpenPartialHomeomorph U K,
          e.source = {x | ρ x.1 < b} ∧ e.target = {y | a < ‖y.1.1‖} ∧
          (∀ x ∈ e.source, let z := tube.symm x.1;
            (e x).1.1 = ρ x.1 • (z.1 : E) ∧ ((e x).1.2 : V) = (ρ x.1)⁻¹ • z.2) ∧
          (∀ (p : Sphere E) (v : V), ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖) ∧
          ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b) ∧
          (∀ x ∈ e.source, ρ x.1 = ‖(e x).1.1‖) ∧
          letI := openOverlapChartedSpace (E := H) e
          IsLocalDiffeomorph I I ∞ (openOverlapGlueInl e) ∧
          CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
          ∃ hMan : IsManifold I ∞ (OpenOverlapGlue e),
            letI := hMan
            letI := linearBoundaryChartedSpace I B (M := W)
            letI := linearBoundaryChartedSpace I B (M := OpenOverlapGlue e)
            ∃ D : I.boundary W ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ I.boundary (OpenOverlapGlue e),
              ∀ x : I.boundary W, ∃ y : U, y.1 = x.1 ∧ (D x).1 = openOverlapGlueInl e y := by
  let K := capOpen (E := E) (V := V) b
  let := capChart
  intro K₀ hK hKfrom hKto hKi
  let := hK
  obtain ⟨ρ, hρ, e, hRadius, hES, hET, hOverlap, hSwap, _, he, hei, hCompact, hT2, hBelow⟩ :=
    exists_framedSurgery_compactHausdorff_with_cutoff I (m := m) (n := n) p₀ q₀ tube hTube hTubeInv
      ha hac hcb hbr hSource
  let U : Opens W := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
  have he' : ContMDiffOn I I ∞ e e.source := hKfrom.comp_contMDiffOn he
  have hei' : ContMDiffOn I I ∞ e.symm e.target := hei.comp hKto.contMDiffOn (fun _ h => h)
  let := openOverlapChartedSpace (E := H) e
  let hMan := openOverlapGlue_isManifold_withCorners I e he' hei'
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
  refine ⟨ρ, hρ, e, hES, hET, hSwap, hRadius, hBelow, hOverlap, hL, hCompact, hT2, hMan, V₀.symm.trans D₁, ?_⟩
  intro x
  exact ⟨(D₀ x).1, hD₀ x, hD₁ (D₀ x)⟩

set_option maxHeartbeats 6300000 in
set_option synthInstance.maxHeartbeats 230000 in
/-- Cutting out an interior framed disk and attaching the surgery cap
gives a compact Hausdorff smooth gluing diffeomorphic along the boundary. The
cap is expressed in an atlas for the common model with corners. -/
theorem exists_interiorFramedSurgery_preserves_boundary
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : LinearBoundaryCoordinates I F)
    (p₀ : Sphere E) (q₀ : Sphere V) (tube : OpenPartialHomeomorph (Sphere E × V) W)
    (hTube : ContMDiffOn ((𝓡 m).prod 𝓘(ℝ, V)) I ∞ tube tube.source)
    (hTubeInv : ContMDiffOn I ((𝓡 m).prod 𝓘(ℝ, V)) ∞ tube.symm tube.target)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hSource : tube.source = univ ×ˢ ball (0 : V) r)
    (capChart : ChartedSpace H (capOpen (E := E) (V := V) b)) :
    let K := capOpen (E := E) (V := V) b
    letI := capChart
    ∀ (_ : IsManifold I ∞ K)
      (_ : ContMDiff ((𝓘(ℝ, E)).prod (𝓡 n)) I ∞ (id : K → K))
      (_ : ContMDiff I ((𝓘(ℝ, E)).prod (𝓡 n)) ∞ (id : K → K))
      (_ : ∀ y : K, I.IsInteriorPoint y),
      ∃ (ρ : W → ℝ) (hρ : Continuous ρ),
        let U : Opens W := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
        ∃ e : OpenPartialHomeomorph U K,
          e.source = {x | ρ x.1 < b} ∧ e.target = {y | a < ‖y.1.1‖} ∧
          (∀ x ∈ e.source, let z := tube.symm x.1;
            (e x).1.1 = ρ x.1 • (z.1 : E) ∧ ((e x).1.2 : V) = (ρ x.1)⁻¹ • z.2) ∧
          letI := openOverlapChartedSpace (E := H) e
          CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
          ∃ hMan : IsManifold I ∞ (OpenOverlapGlue e),
            letI := hMan
            letI := linearBoundaryChartedSpace I B (M := W)
            letI := linearBoundaryChartedSpace I B (M := OpenOverlapGlue e)
            ∃ D : I.boundary W ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ I.boundary (OpenOverlapGlue e),
              ∀ x : I.boundary W, ∃ y : U, y.1 = x.1 ∧ (D x).1 = openOverlapGlueInl e y := by
  intro K hK hKfrom hKto hKi
  obtain ⟨ρ, hρ, e, hES, hET, hSwap, _, _, _, _, hCompact, hT2, hMan, D, hD⟩ :=
    exists_interiorFramedSurgery_preserves_boundary_with_radial_data I B p₀ q₀ tube
      hTube hTubeInv ha hac hcb hbr hSource capChart hK hKfrom hKto hKi
  exact ⟨ρ, hρ, e, hES, hET, hSwap, hCompact, hT2, hMan, D, hD⟩

end

end Uniruledness.AbelianCover
