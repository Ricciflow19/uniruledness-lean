import Uniruledness.AbelianCover.OpenOverlapManifold
import Uniruledness.AbelianCover.HalfSpaceChartFamilyAlignment
import Uniruledness.AbelianCover.HalfSpaceBoundaryCoordinateExtensions

/-!
# Smooth oriented gluing of two half-space manifolds along a connected overlap
-/

namespace Uniruledness.AbelianCover

open Function Filter Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev H (n : ℕ) [NeZero n] := EuclideanHalfSpace n
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev I (n : ℕ) [NeZero n] := 𝓡∂ n
private abbrev R (n : ℕ) [NeZero n] := H n ≃ₘ^∞⟮I n,I n⟯ H n

universe u

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {n : ℕ} [NeZero n] [ChartedSpace (H n) M] [ChartedSpace (H n) N]
  [IsManifold (I n) ∞ M] [IsManifold (I n) ∞ N]

private abbrev G (e : OpenPartialHomeomorph M N) := OpenOverlapGlue e
private abbrev Chart (e : OpenPartialHomeomorph M N) (n : ℕ) [NeZero n] := OpenPartialHomeomorph (G e) (H n)

private def leftCharts (e : OpenPartialHomeomorph M N) : Set (Chart e n) :=
  {c | ∃ d ∈ atlas (H n) M, c = d.lift_openEmbedding (openOverlapGlueInl_isOpenEmbedding e)}

private def rightCharts (e : OpenPartialHomeomorph M N) : Set (Chart e n) :=
  {c | ∃ d ∈ atlas (H n) N, c = d.lift_openEmbedding (openOverlapGlueInr_isOpenEmbedding e)}

private def alignedCharts (e : OpenPartialHomeomorph M N) (r : R n) : Set (Chart e n) :=
  leftCharts e ∪ (fun c => halfSpaceChartPostcompose c r) '' rightCharts e

private theorem alignedCharts_cover (e : OpenPartialHomeomorph M N) (r : R n) (x : G e) :
    ∃ c ∈ alignedCharts e r, x ∈ c.source := by
  rcases openOverlapGlue_cover e x with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · let c := chartAt (H n) y
    exact ⟨c.lift_openEmbedding (openOverlapGlueInl_isOpenEmbedding e),
      Or.inl ⟨c,chart_mem_atlas _ _,rfl⟩,mem_image_of_mem _ (mem_chart_source _ _)⟩
  · let c := chartAt (H n) y
    let d := c.lift_openEmbedding (openOverlapGlueInr_isOpenEmbedding e)
    refine ⟨halfSpaceChartPostcompose d r,Or.inr ⟨d,⟨c,chart_mem_atlas _ _,rfl⟩,rfl⟩,?_⟩
    rw [halfSpaceChartPostcompose_source]
    exact mem_image_of_mem _ (mem_chart_source _ _)

/-- The charted structure of the gluing with an alignment on the right
piece; the left charts are exactly their original lifted charts. -/
@[instance_reducible]
def alignedHalfSpaceGlueChartedSpace (e : OpenPartialHomeomorph M N) (r : R n) :
    ChartedSpace (H n) (G e) where
  atlas := alignedCharts e r
  chartAt x := (alignedCharts_cover e r x).choose
  mem_chart_source x := (alignedCharts_cover e r x).choose_spec.2
  chart_mem_atlas x := (alignedCharts_cover e r x).choose_spec.1

private theorem family_overlap_eq (e : OpenPartialHomeomorph M N) :
    halfSpaceChartFamilyOverlap (leftCharts (n := n) e) (rightCharts (n := n) e) =
      openOverlapGlueInl e '' e.source := by
  ext x
  constructor
  · rintro ⟨c,⟨c₀,hc,rfl⟩,d,⟨d₀,hd,rfl⟩,hx⟩
    obtain ⟨p,hp,hpx⟩ := hx.1
    obtain ⟨q,hq,hqx⟩ := hx.2
    exact ⟨p,(openOverlapGlueInl_eq_inr_iff e p q).mp (hpx.trans hqx.symm) |>.1,hpx⟩
  · rintro ⟨p,hp,rfl⟩
    let c := chartAt (H n) p
    let d := chartAt (H n) (e p)
    refine ⟨c.lift_openEmbedding (openOverlapGlueInl_isOpenEmbedding e),⟨c,chart_mem_atlas _ _,rfl⟩,
      d.lift_openEmbedding (openOverlapGlueInr_isOpenEmbedding e),⟨d,chart_mem_atlas _ _,rfl⟩,
      mem_image_of_mem _ (mem_chart_source _ _),?_⟩
    rw [(openOverlapGlueInl_eq_inr_iff e p (e p)).mpr ⟨hp,rfl⟩]
    exact mem_image_of_mem _ (mem_chart_source _ _)

private theorem halfSpace_interior_iff_chart_pos {P : Type*} [TopologicalSpace P]
    [ChartedSpace (H n) P] [IsManifold (I n) ∞ P] (c : OpenPartialHomeomorph P (H n))
    (hc : c ∈ atlas (H n) P) (x : P) (hx : x ∈ c.source) :
    (I n).IsInteriorPoint x ↔ 0 < (I n (c x)) 0 := by
  rw [(I n).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) hc hx]
  have he : c.extend (I n) x ∈ interior (c.extend (I n)).target ↔
      c.extend (I n) x ∈ interior (range (I n)) :=
    ⟨fun hz => c.interior_extend_target_subset_interior_range (I := I n) hz,
      c.mem_interior_extend_target (c.map_source hx)⟩
  rw [he,interior_range_modelWithCornersEuclideanHalfSpace]
  rfl

set_option maxHeartbeats 13000000 in
/-- A smooth overlap of positively oriented half-space atlases with
preconnected source admits an oriented smooth gluing atlas. This atlas
retains the original left inclusion as a local diffeomorphism, and
interior points of the right piece remain interior. -/
theorem exists_oriented_connected_halfSpace_gluing (hn : 1 < n) (e : OpenPartialHomeomorph M N)
    (hConn : IsPreconnected e.source)
    (he : ContMDiffOn (I n) (I n) ∞ e e.source)
    (hei : ContMDiffOn (I n) (I n) ∞ e.symm e.target)
    (hM : PositiveJacobianAtlas (I n) M) (hN : PositiveJacobianAtlas (I n) N) :
    ∃ A : ChartedSpace (H n) (G e),
      letI := A
      IsManifold (I n) ∞ (G e) ∧ PositiveJacobianAtlas (I n) (G e) ∧
      IsLocalDiffeomorph (I n) (I n) ∞ (openOverlapGlueInl e) ∧
      (∀ y : N, (I n).IsInteriorPoint y → (I n).IsInteriorPoint (openOverlapGlueInr e y)) := by
  letI old : ChartedSpace (H n) (G e) := openOverlapChartedSpace (E := H n) e
  letI oldSmooth : IsManifold (I n) ∞ (G e) := openOverlapGlue_isManifold_withCorners (I n) e he hei
  let A := leftCharts (n := n) e
  let B := rightCharts (n := n) e
  have hA : A ⊆ IsManifold.maximalAtlas (I n) ∞ (G e) :=
    fun c hc => (contDiffGroupoid ∞ (I n)).subset_maximalAtlas (Or.inl hc)
  have hB : B ⊆ IsManifold.maximalAtlas (I n) ∞ (G e) :=
    fun c hc => (contDiffGroupoid ∞ (I n)).subset_maximalAtlas (Or.inr hc)
  have hAA : ∀ c ∈ A, ∀ d ∈ A, ∀ x ∈ c.source ∩ d.source, 0 < halfSpaceChartJacobian c d x := by
    rintro c ⟨c₀,hc,rfl⟩ d ⟨d₀,hd,rfl⟩ x hx
    obtain ⟨p,hp,rfl⟩ := hx.1
    obtain ⟨q,hq,heq⟩ := hx.2
    have hqp := (openOverlapGlueInl_isOpenEmbedding e).injective heq
    subst q
    unfold halfSpaceChartJacobian halfSpaceCoordinateChange
    rw [OpenPartialHomeomorph.lift_openEmbedding_trans,c₀.lift_openEmbedding_apply]
    exact hM c₀ hc d₀ hd _ (halfSpaceChartCoordinateOverlap_point c₀ d₀ p ⟨hp,hq⟩)
  have hBB : ∀ c ∈ B, ∀ d ∈ B, ∀ x ∈ c.source ∩ d.source, 0 < halfSpaceChartJacobian c d x := by
    rintro c ⟨c₀,hc,rfl⟩ d ⟨d₀,hd,rfl⟩ x hx
    obtain ⟨p,hp,rfl⟩ := hx.1
    obtain ⟨q,hq,heq⟩ := hx.2
    have hqp := (openOverlapGlueInr_isOpenEmbedding e).injective heq
    subst q
    unfold halfSpaceChartJacobian halfSpaceCoordinateChange
    rw [OpenPartialHomeomorph.lift_openEmbedding_trans,c₀.lift_openEmbedding_apply]
    exact hN c₀ hc d₀ hd _ (halfSpaceChartCoordinateOverlap_point c₀ d₀ p ⟨hp,hq⟩)
  have hC : IsPreconnected (halfSpaceChartFamilyOverlap A B) := by
    change IsPreconnected (halfSpaceChartFamilyOverlap (leftCharts (n := n) e) (rightCharts (n := n) e))
    rw [family_overlap_eq]
    exact hConn.image _ (openOverlapGlueInl_isOpenEmbedding e).continuous.continuousOn
  obtain ⟨r,hFix,hAB,hBB'⟩ := halfSpaceChartFamily_exists_alignment A B hn hA hB hAA hBB hC
  have hNewMax : alignedCharts e r ⊆ IsManifold.maximalAtlas (I n) ∞ (G e) := by
    rintro c (hc | ⟨d,hd,rfl⟩)
    · exact hA hc
    · exact halfSpaceChartPostcompose_mem_maximalAtlas d r (hB hd)
  have hCompatible : ∀ c d : Chart e n, c ∈ alignedCharts e r → d ∈ alignedCharts e r →
      c.symm.trans d ∈ contDiffGroupoid ∞ (I n) :=
    fun _ _ hc hd => IsManifold.compatible_of_mem_maximalAtlas (hNewMax hc) (hNewMax hd)
  have hNewPos : ∀ c ∈ alignedCharts e r, ∀ d ∈ alignedCharts e r,
      ∀ x ∈ c.source ∩ d.source, 0 < halfSpaceChartJacobian c d x := by
    rintro c (hc | ⟨c₀,hc₀,rfl⟩) d (hd | ⟨d₀,hd₀,rfl⟩) x hx
    · exact hAA c hc d hd x hx
    · exact hAB c hc d₀ hd₀ x (by simpa using hx)
    · apply halfSpaceChartJacobian_reverse_pos d (halfSpaceChartPostcompose c₀ r)
        (hA hd) (halfSpaceChartPostcompose_mem_maximalAtlas c₀ r (hB hc₀)) x ⟨hx.2,hx.1⟩
      exact hAB d hd c₀ hc₀ x ⟨hx.2,by simpa using hx.1⟩
    · exact hBB' c₀ hc₀ d₀ hd₀ x (by simpa using hx)
  let new := alignedHalfSpaceGlueChartedSpace e r
  have hGrp : @HasGroupoid (H n) _ (G e) _ new (contDiffGroupoid ∞ (I n)) :=
    ⟨fun hc hd => hCompatible _ _ hc hd⟩
  have hSmooth : @IsManifold ℝ _ (E n) _ _ (H n) _ (I n) ∞ (G e) _ new :=
    @IsManifold.mk ℝ _ (E n) _ _ (H n) _ (I n) ∞ (G e) _ new hGrp
  refine ⟨new,?_⟩
  letI : ChartedSpace (H n) (G e) := new
  letI : IsManifold (I n) ∞ (G e) := hSmooth
  refine ⟨hSmooth,?_,?_,?_⟩
  · intro c hc d hd w hw
    let x := c.symm ((I n).symm w)
    have hx : x ∈ c.source ∩ d.source := ⟨c.map_target hw.1.1,hw.1.2⟩
    have h := hNewPos c hc d hd x hx
    have hw' : (I n) (c x) = w := by
      change (I n) (c (c.symm ((I n).symm w))) = w
      rw [c.right_inv hw.1.1,(I n).right_inv hw.2]
    unfold halfSpaceChartJacobian halfSpaceCoordinateChange at h
    rwa [hw'] at h
  · apply isLocalDiffeomorph_of_lifted_charts_withCorners (I n) (openOverlapGlueInl_isOpenEmbedding e)
    intro c hc
    exact Or.inl ⟨c,hc,rfl⟩
  · intro y hy
    let c := chartAt (H n) y
    let d := c.lift_openEmbedding (openOverlapGlueInr_isOpenEmbedding e)
    let d' := halfSpaceChartPostcompose d r
    have hSrc : openOverlapGlueInr e y ∈ d'.source := by
      rw [halfSpaceChartPostcompose_source]
      exact mem_image_of_mem _ (mem_chart_source _ _)
    have hd' : d' ∈ atlas (H n) (G e) := Or.inr ⟨d,⟨c,chart_mem_atlas _ _,rfl⟩,rfl⟩
    apply (halfSpace_interior_iff_chart_pos d' hd' _ hSrc).mpr
    change 0 < (r (c.lift_openEmbedding (openOverlapGlueInr_isOpenEmbedding e) (openOverlapGlueInr e y))).val 0
    rw [hFix,c.lift_openEmbedding_apply]
    exact (halfSpace_interior_iff_chart_pos c (chart_mem_atlas _ _) y (mem_chart_source _ _)).mp hy

end

end Uniruledness.AbelianCover
