import Uniruledness.AbelianCover.DenseComplementFundamentalGroup
import Uniruledness.AbelianCover.ManifoldSimplyConnectedBasis
import Uniruledness.AbelianCover.PuncturedRealBallSimplyConnected

/-! Removing a framed sphere of codimension at least three leaves
the fundamental group unchanged. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped Manifold

noncomputable section

universe u

variable {E V F H W : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace W]
  [ChartedSpace H W] [T2Space W]
  {n : ℕ} [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (E : Type u) [NormedAddCommGroup E] := sphere (0 : E) 1

/-- The image of the zero section of the framed tube. -/
def framedTubeCore (tube : OpenPartialHomeomorph (Sphere E × V) W) : Set W :=
  range (fun p : Sphere E => tube (p, 0))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem framedTubeCore_isClosed (tube : OpenPartialHomeomorph (Sphere E × V) W)
    {r : ℝ} (hr : 0 < r) (hTube : tube.source = univ ×ˢ ball (0 : V) r) :
    IsClosed (framedTubeCore tube) := by
  have hC : Continuous (fun p : Sphere E => tube (p, (0 : V))) :=
    tube.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      (fun p => hTube.symm ▸ ⟨mem_univ p, mem_ball_self hr⟩)
  exact (isCompact_range hC).isClosed

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [T2Space W] in
private theorem framedTube_mem_core_iff (tube : OpenPartialHomeomorph (Sphere E × V) W)
    {r : ℝ} (hr : 0 < r) (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    {z : Sphere E × V} (hz : z ∈ tube.source) :
    tube z ∈ framedTubeCore tube ↔ z.2 = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    have hp' : (p, (0 : V)) ∈ tube.source := hTube.symm ▸ ⟨mem_univ p, mem_ball_self hr⟩
    exact congrArg Prod.snd (tube.injOn hz hp' hp.symm)
  · intro hz'
    exact ⟨z.1, congrArg tube (Prod.ext rfl hz'.symm)⟩

private theorem simplyConnected_image_of_openPartialHomeomorph
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) {A : Set X}
    (hA : IsOpen A) (hAS : A ⊆ e.source) (h : IsSimplyConnected A) : IsSimplyConnected (e '' A) := by
  let t := e.restrOpen A hA
  have hSrc : t.source = A := by rw [OpenPartialHomeomorph.restrOpen_source, inter_eq_right.mpr hAS]
  have hTar : t.target = e '' A := by
    rw [← t.image_source_eq_target, hSrc]
    rfl
  let D := (Homeomorph.setCongr hSrc.symm).trans
    (t.toHomeomorphSourceTarget.trans (Homeomorph.setCongr hTar))
  let := h.simplyConnectedSpace
  exact D.symm.toHomotopyEquiv.simplyConnectedSpace

set_option maxHeartbeats 10000000 in
/-- The complement of the core meets a simply connected open basis in
simply connected sets when the normal dimension is at least three. -/
theorem framedTubeCore_complement_simplyConnected_basis
    {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    (I : ModelWithCorners ℝ F H)
    (tube : OpenPartialHomeomorph (Sphere E × V) W)
    {r : ℝ} (hr : 0 < r) (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (hn : 1 < n) (q₀ : Sphere V)
    (x : W) (O : Set W) (hO : IsOpen O) (hx : x ∈ O) :
    ∃ U : Set W, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ IsSimplyConnected U ∧
      IsSimplyConnected ((framedTubeCore tube)ᶜ ∩ U) := by
  let D := (framedTubeCore tube)ᶜ
  by_cases hxC : x ∈ framedTubeCore tube
  · obtain ⟨p, rfl⟩ := hxC
    have hp : (p, (0 : V)) ∈ tube.source := hTube.symm ▸ ⟨mem_univ p, mem_ball_self hr⟩
    obtain ⟨A, B, hA, hB, hpA, h0B, hBox⟩ :=
      isOpen_prod_iff.mp (tube.isOpen_inter_preimage hO) p (0 : V) ⟨hp, hx⟩
    obtain ⟨A', hA', hpA', hA'A, hAS⟩ :=
      exists_simplyConnected_open_chart_neighborhood (𝓡 m) p hA hpA
    obtain ⟨s, hs, hBall⟩ := Metric.isOpen_iff.mp hB 0 h0B
    let L := ball (0 : V) s
    let S := A' ×ˢ L
    let S' := A' ×ˢ (L \ {0})
    have hSrc : S ⊆ tube.source := (prod_mono hA'A hBall).trans (hBox.trans inter_subset_left)
    have hDst : tube '' S ⊆ O := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hBox (prod_mono hA'A hBall hz)).2
    have hImg : D ∩ tube '' S = tube '' S' := by
      ext y
      constructor
      · rintro ⟨hy, z, hz, rfl⟩
        exact ⟨z, ⟨hz.1, hz.2, fun h0 => hy
          ((framedTube_mem_core_iff tube hr hTube (hSrc hz)).mpr (mem_singleton_iff.mp h0))⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        have hzS : z ∈ S := ⟨hz.1, hz.2.1⟩
        exact ⟨fun hc => hz.2.2 (mem_singleton_iff.mpr
          ((framedTube_mem_core_iff tube hr hTube (hSrc hzS)).mp hc)), ⟨z, hzS, rfl⟩⟩
    have hOpenL : IsOpen L := isOpen_ball
    have hOpenS : IsOpen S := hA'.prod hOpenL
    have hOpenS' : IsOpen S' := hA'.prod (hOpenL.sdiff isClosed_singleton)
    let := hAS.simplyConnectedSpace
    let : ContractibleSpace L := contractibleSpace_ball hs
    let : SimplyConnectedSpace (A' × L) := simplyConnectedSpace_prod_of_simplyConnected _ _
    let : SimplyConnectedSpace (L \ {0} : Set V) := isSimplyConnected_puncturedRealBall hn q₀ hs
    let : SimplyConnectedSpace (A' × ↥(L \ {0} : Set V)) := simplyConnectedSpace_prod_of_simplyConnected _ _
    have hS : IsSimplyConnected S := (Homeomorph.Set.prod A' L).toHomotopyEquiv.simplyConnectedSpace
    have hS' : IsSimplyConnected S' := (Homeomorph.Set.prod A' (L \ {0})).toHomotopyEquiv.simplyConnectedSpace
    refine ⟨tube '' S, tube.isOpen_image_of_subset_source hOpenS hSrc, ⟨(p, 0), ⟨hpA', mem_ball_self hs⟩, rfl⟩,
      hDst, simplyConnected_image_of_openPartialHomeomorph tube hOpenS hSrc hS, ?_⟩
    change IsSimplyConnected (D ∩ tube '' S)
    rw [hImg]
    exact simplyConnected_image_of_openPartialHomeomorph tube hOpenS'
      (fun _ hz => hSrc ⟨hz.1, hz.2.1⟩) hS'
  · have hD : IsOpen D := (framedTubeCore_isClosed tube hr hTube).isOpen_compl
    obtain ⟨U, hU, hxU, hUOD, hUS⟩ :=
      exists_simplyConnected_open_chart_neighborhood I x (hO.inter hD) ⟨hx, hxC⟩
    have hEq : D ∩ U = U := inter_eq_right.mpr (hUOD.trans inter_subset_right)
    exact ⟨U, hU, hxU, hUOD.trans inter_subset_left, hUS, hEq.symm ▸ hUS⟩

/-- The complement is dense since each chart neighborhood has a
nonempty simply connected intersection with it. -/
theorem framedTubeCore_complement_dense
    {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    (I : ModelWithCorners ℝ F H) (tube : OpenPartialHomeomorph (Sphere E × V) W)
    {r : ℝ} (hr : 0 < r) (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (hn : 1 < n) (q₀ : Sphere V) :
    Dense (framedTubeCore tube)ᶜ := by
  intro x
  apply _root_.mem_closure_iff.mpr
  intro O hO hxO
  obtain ⟨U, _, _, hUO, _, hUS⟩ :=
    framedTubeCore_complement_simplyConnected_basis (m := m) I tube hr hTube hn q₀ x O hO hxO
  obtain ⟨y, hyD, hyU⟩ := hUS.nonempty
  exact ⟨y, hUO hyU, hyD⟩

set_option maxHeartbeats 6000000 in
/-- The inclusion of the complement of the core induces a bijection
on fundamental groups. -/
theorem framedTubeCore_complement_fundamentalGroup_bijective
    [ConnectedSpace W] [LocallyPathConnectedSpace W]
    {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    (I : ModelWithCorners ℝ F H)
    (tube : OpenPartialHomeomorph (Sphere E × V) W)
    {r : ℝ} (hr : 0 < r) (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (hn : 1 < n) (q₀ : Sphere V) (o : ↥((framedTubeCore tube)ᶜ)) :
    Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥((framedTubeCore tube)ᶜ), W)) o) := by
  let D := (framedTubeCore tube)ᶜ
  have hBasis := framedTubeCore_complement_simplyConnected_basis (m := m) I tube hr hTube hn q₀
  have hDense : Dense D := framedTubeCore_complement_dense (m := m) I tube hr hTube hn q₀
  exact fundamentalGroup_map_bijective_of_dense_complement_chartBasis D hDense hBasis o

/-- A framed sphere of codimension at least three can be removed from
a simply connected manifold without changing simple connectivity. -/
theorem framedTubeCore_complement_simplyConnected
    [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
    {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    (I : ModelWithCorners ℝ F H)
    (tube : OpenPartialHomeomorph (Sphere E × V) W)
    {r : ℝ} (hr : 0 < r) (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (hn : 1 < n) (q₀ : Sphere V) :
    IsSimplyConnected (framedTubeCore tube)ᶜ := by
  let D := (framedTubeCore tube)ᶜ
  have hDense : Dense D := framedTubeCore_complement_dense (m := m) I tube hr hTube hn q₀
  have hBasis := framedTubeCore_complement_simplyConnected_basis (m := m) I tube hr hTube hn q₀
  have hPath : IsPathConnected D := isPathConnected_of_dense_of_local_intersections D hDense
    (fun x => by
      obtain ⟨U, hU, hxU, _, _, hDU⟩ := hBasis x univ isOpen_univ (mem_univ _)
      exact ⟨U, hU, hxU, hDU.isPathConnected⟩)
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨isPathConnected_iff_pathConnectedSpace.mp hPath, ?_⟩
  intro o p
  have h := (framedTubeCore_complement_fundamentalGroup_bijective (m := m) I tube hr hTube hn q₀ o).injective
    (Subsingleton.elim
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(D, W)) o
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(D, W)) o 1))
  exact Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath h)

end

end Uniruledness.AbelianCover
