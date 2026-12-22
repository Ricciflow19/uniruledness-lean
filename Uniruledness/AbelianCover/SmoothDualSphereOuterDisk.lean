import Uniruledness.AbelianCover.DualSphereOuterAffine
import Uniruledness.AbelianCover.RelativeEmbeddingIntoCompactManifold

/-! The exterior filling of a dual sphere can be smoothed and
embedded in inverse affine coordinates, preserving the cap collar
and avoiding the entire belt family. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev H (n : ℕ) := J (Euc (n + 2))
private abbrev D := closedBall (0 : ℂ) 1
private abbrev Sphere (n : ℕ) := sphere (0 : Euc (n + 1)) 1

variable {M Y ι : Type} [Finite ι] [TopologicalSpace M] [TopologicalSpace Y]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) Y]
  {A : ι → FramedInteriorCircleTube (H n) M (n + 1)}
  {a b : ℝ} {ρ : ι → M → ℝ} {hρ : ∀ i, Continuous (ρ i)}

namespace FramedCircleFamilySurgeryCover

/-- The union of all marked belt spheres is closed in a Hausdorff
surgery result. -/
theorem isClosed_beltSphere_union [T2Space Y]
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (hb : 0 < b) : IsClosed (⋃ j, range (S.beltSphere hb j)) := by
  let := circleSurgeryCapEuclideanChartedSpace n b
  apply isClosed_iUnion_of_finite
  intro j
  have h : Continuous (S.beltSphere hb j) :=
    (S.cap_local j).contMDiff.continuous.comp
      ((continuous_const.prodMk continuous_id).subtype_mk _)
  exact (isCompact_range h).isClosed

set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 600000 in
/-- Smooth the outer coordinate disk of any continuous marked dual
sphere. Keep its cap collar fixed and retain a homotopy relative to
that collar, for use in transporting tangent frames. -/
theorem exists_smooth_outer_disk_of_marked_dual_sphere
    [T2Space Y] [CompactSpace Y] [Nonempty Y] [IsManifold (H n) ∞ Y]
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (hn : 3 ≤ n) (hb : 0 < b) (i : ι) (q : Sphere n) {r : ℝ} (hr : 0 < r) (hrb : r < b)
    (F : C(OnePoint ℂ, Y))
    (hF : ∀ z : D, F (wallSphereDiskChart 0 z) = S.beltCrossingDisk q hr hrb i z)
    (hDual : ∀ j z v, F z = S.beltSphere hb j v →
      j = i ∧ z = ((0 : ℂ) : OnePoint ℂ) ∧ v = q) :
    ∃ (g : ℂ → Y) (hg : ContMDiffOn (J ℂ) (H n) ∞ g (closedBall 0 3)),
      IsClosedEmbedding (fun z : closedBall (0 : ℂ) 3 => g z.val) ∧
      (∀ z ∈ closedBall 0 3, Injective (mfderiv (J ℂ) (H n) g z)) ∧
      EqOn g (F.comp complexSphereInverseAffineChart) (closedBall 0 3 \ ball 0 2) ∧
      Disjoint (g '' ball 0 2) (range (S.capNormalDisk i q)) ∧
      MapsTo g (closedBall 0 3) (⋃ j, range (S.beltSphere hb j))ᶜ ∧
      ((F.comp complexSphereInverseAffineChart).comp (ContinuousMap.subtypeVal (closedBall (0 : ℂ) 3))).HomotopicRel
        ⟨fun z : closedBall (0 : ℂ) 3 => g z.val,
          continuousOn_iff_continuous_domRestrict.mp hg.continuousOn⟩
        (Subtype.val ⁻¹' (closedBall 0 3 \ ball 0 2)) := by
  let f := F.comp complexSphereInverseAffineChart
  let K := closedBall (0 : ℂ) 3
  let L := K \ ball 0 2
  let O := dualSphereOuterAnnulus
  let W := (⋃ j, range (S.beltSphere hb j))ᶜ
  obtain ⟨hSm, hInj, hImm⟩ := S.dualSphere_outerAffine_smooth_immersion i q hr hrb F hF
  have hLO : L ⊆ O := by
    intro z hz
    have hz' : 2 ≤ ‖z‖ := le_of_not_gt (fun ht => hz.2 (mem_ball_zero_iff.mpr ht))
    exact (show (1 : ℝ) < 2 by norm_num).trans_le hz'
  have hRegion : MapsTo f K W := by
    intro z _ hz
    obtain ⟨j, v, hv⟩ := mem_iUnion.mp hz
    exact complexSphereInverseAffineChart_ne_origin z
      (hDual j (complexSphereInverseAffineChart z) v hv.symm).2.1
  have hW : IsOpen W := (S.isClosed_beltSphere_union hb).isOpen_compl
  obtain ⟨hk, _⟩ := S.capNormalDisk_smooth_immersion i q
  have hDim : 2 * finrank ℝ ℂ < finrank ℝ (Euc (n + 2)) := by
    rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin]
    omega
  have hDim' : finrank ℝ ℂ + finrank ℝ ℂ < finrank ℝ (Euc (n + 2)) := by omega
  obtain ⟨g, hg, hEmb, hGImm, hAvoid, hMarked, hHom⟩ :=
    exists_relative_immersed_embedding_into_compact_manifold_in_open_region
      f (isCompact_closedBall _ _) (isClosed_closedBall.inter isOpen_ball.isClosed_compl)
      (show L ⊆ K from sdiff_subset) O.isOpen hLO hSm hk hDim hDim'
      (hInj.mono hLO) (fun z hz => hImm z (hLO hz))
      (isCompact_closedBall _ _) (Subset.rfl) hW hRegion
  refine ⟨g, hg, hEmb, hGImm, ?_, hAvoid.mono_left (image_mono ?_), hMarked, hHom⟩
  · intro z hz
    have he := hHom.fst_eq_snd (x := (⟨z, hz.1⟩ : K)) hz
    exact he.symm
  · intro z hz
    exact ⟨ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 3)) hz,
      fun h => h.2 hz⟩

set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 600000 in
/-- Smooth the outer coordinate disk of the dual sphere, with its
outer annulus fixed. The embedded disk avoids all belt spheres,
and its unfixed inner disk avoids the whole marked cap plane.
The unchanged cap collar supplies the overlap for the two smooth
pieces. -/
theorem exists_smooth_embedded_dual_outer_disk
    [T2Space Y] [CompactSpace Y] [Nonempty Y] [IsManifold (H n) ∞ Y]
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (hn : 3 ≤ n) (ha : 0 < a) (hab : a < b) (hRad : ∀ i, b < (A i).radius)
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hOff : ∀ i, EqOn (ρ i) (fun _ => b) (A i).tube.targetᶜ)
    (hSC : SimplyConnectedSpace (circleFamilySurgeryExterior a hρ))
    (i : ι) (q : Sphere n) {r : ℝ} (har : a < r) (hrb : r < b) :
    ∃ (F : C(OnePoint ℂ, Y)) (g : ℂ → Y),
      (∀ z : D, F (wallSphereDiskChart 0 z) = S.beltCrossingDisk q (ha.trans har) hrb i z) ∧
      ContMDiffOn (J ℂ) (H n) ∞ g (closedBall 0 3) ∧
      IsClosedEmbedding (fun z : closedBall (0 : ℂ) 3 => g z.val) ∧
      (∀ z ∈ closedBall 0 3, Injective (mfderiv (J ℂ) (H n) g z)) ∧
      EqOn g (F.comp complexSphereInverseAffineChart) (closedBall 0 3 \ ball 0 2) ∧
      Disjoint (g '' ball 0 2) (range (S.capNormalDisk i q)) ∧
      MapsTo g (closedBall 0 3) (⋃ j, range (S.beltSphere (ha.trans hab) j))ᶜ := by
  obtain ⟨F, hF, _, _, hDual⟩ :=
    S.exists_dual_sphere_of_simplyConnected_exterior ha hab hRad hDisj hRadius hOff hSC i q har hrb
  obtain ⟨g, hg, hEmb, hGImm, hEq, hAvoid, hMarked, _⟩ :=
    S.exists_smooth_outer_disk_of_marked_dual_sphere hn (ha.trans hab) i q (ha.trans har) hrb F hF hDual
  exact ⟨F, g, hF, hg, hEmb, hGImm, hEq, hAvoid, hMarked⟩

end FramedCircleFamilySurgeryCover

end

end Uniruledness.AbelianCover
