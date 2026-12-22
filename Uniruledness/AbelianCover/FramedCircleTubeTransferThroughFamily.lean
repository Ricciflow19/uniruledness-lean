import Uniruledness.AbelianCover.FramedCircleFamilyOverlapTopology
import Uniruledness.AbelianCover.FramedCircleTubeRetainedTransfer
import Uniruledness.AbelianCover.LocalDiffeomorphismOpenRange
import Uniruledness.AbelianCover.FramedSurgeryRadialCutoff

/-! A framed tube disjoint from a whole surgery family keeps all its
coordinates and its radial cutoff in the final surgery manifold. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace Filter
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M Y ι : Type} [Finite ι] [TopologicalSpace M] [TopologicalSpace Y]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) Y]
  {A : ι → FramedInteriorCircleTube (J n) M (n + 1)}
  {a b : ℝ} {ρ : ι → M → ℝ} {hρ : ∀ i, Continuous (ρ i)}

namespace FramedCircleFamilySurgeryCover

set_option maxHeartbeats 9500000 in
/-- A disjoint extra tube can be transported through the common
retained exterior of a family surgery, with its prescribed radial
cutoff constant on every attached cap. -/
theorem exists_transferred_extra_tube_with_cutoff
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (ha : 0 < a) (hab : a < b) (hRad : ∀ i, b < (A i).radius)
    (hOff : ∀ i, EqOn (ρ i) (fun _ => b) (A i).tube.targetᶜ)
    (C : FramedInteriorCircleTube (J n) M (n + 1))
    (hDisj : ∀ i, Disjoint (A i).tube.target C.tube.target)
    {d : ℝ} (hd : d < C.radius)
    (τ : M → ℝ) (hτ : Continuous τ)
    (hRadius : ∀ p v, ‖v‖ ≤ d → τ (C.tube (p, v)) = ‖v‖)
    (hBelow : ∀ s ≤ d, τ ⁻¹' Iio s = C.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) s))
    (hτOff : EqOn τ (fun _ => d) C.tube.targetᶜ) :
    let U := circleFamilySurgeryExterior a hρ
    ∃ (C' : FramedInteriorCircleTube (J n) Y (n + 1)) (σ : Y → ℝ),
      C'.radius = C.radius ∧ Continuous σ ∧
      (∀ x : U, σ (S.exterior x) = τ x.val) ∧
      (∀ i y, σ (S.cap i y) = d) ∧
      (∀ z ∈ C.tube.source, ∃ x : U, x.val = C.tube z ∧ C'.tube z = S.exterior x) ∧
      (∀ p v, ‖v‖ ≤ d → σ (C'.tube (p, v)) = ‖v‖) ∧
      (∀ s ≤ d, σ ⁻¹' Iio s = C'.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) s)) ∧
      EqOn σ (fun _ => d) C'.tube.targetᶜ ∧
      C'.tube.target = S.exterior '' (Subtype.val ⁻¹' C.tube.target) ∧
      (∀ p, ∃ x : U, x.val = C.core p ∧ C'.core p = S.exterior x) := by
  classical
  intro U
  have hKeep : C.tube.target ⊆ U := by
    intro x hx i
    change a < ρ i x
    rw [hOff i (fun h => disjoint_left.mp (hDisj i) h hx)]
    exact hab
  have hEmb : IsOpenEmbedding S.exterior := (isOpenEmbedding_iff_continuous_injective_isOpenMap).mpr
    ⟨S.exterior_local.contMDiff.continuous, S.exterior_injective, S.exterior_local.isOpenMap⟩
  let := circleSurgeryCapEuclideanChartedSpace n b
  have hCapOpen (i : ι) : IsOpen (range (S.cap i)) := (S.cap_local i).image.isOpen
  obtain ⟨C', hTarget, hCore, hR, hCoord⟩ :=
    exists_transferred_framed_interior_circle_tube_with_coordinates C U hKeep S.exterior S.exterior_local hEmb
  let O := range S.exterior
  let D : U ≃ₜ O := hEmb.isEmbedding.toHomeomorph
  let σ (y : Y) := if h : y ∈ O then τ (D.symm ⟨y, h⟩).val else d
  have hLeft (x : U) : σ (S.exterior x) = τ x.val := by
    have hx : S.exterior x ∈ O := mem_range_self x
    change (if h : S.exterior x ∈ O then τ (D.symm ⟨S.exterior x, h⟩).val else d) = _
    rw [dite_eq_left hx]
    exact congrArg (fun u : U => τ u.val) (D.symm_apply_apply x)
  have hRight (i : ι) (y : circleSurgeryCap n b) : σ (S.cap i y) = d := by
    by_cases hy : S.cap i y ∈ O
    · obtain ⟨x, hx⟩ := hy
      rw [← hx, hLeft]
      have ht := S.exterior_mem_tube_target_of_cap ha hRad i x ⟨y, hx.symm⟩
      exact hτOff (fun h => disjoint_left.mp (hDisj i) ht h)
    · exact dite_eq_right hy
  have hOpen : IsOpen O := hEmb.isOpen_range
  have hContOn : ContinuousOn σ O := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : (O.domRestrict σ) = τ ∘ Subtype.val ∘ D.symm := by
      funext y
      change σ y.val = τ (D.symm y).val
      rw [show σ y.val = _ from dite_eq_left y.property]
    rw [he]
    exact (hτ.comp continuous_subtype_val).comp D.symm.continuous
  have hσ : Continuous σ := by
    apply continuous_iff_continuousAt.mpr
    intro y
    rcases S.cover y with hy | hy
    · exact hContOn.continuousAt (hOpen.mem_nhds hy)
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.mp hy
      apply (continuousAt_const : ContinuousAt (fun _ : Y => d) (S.cap i z)).congr_of_eventuallyEq
      filter_upwards [(hCapOpen i).eventually_mem (mem_range_self z)] with x hx
      obtain ⟨z', rfl⟩ := hx
      exact hRight i z'
  have hSrc : C'.tube.source = C.tube.source := by rw [C'.tube_source, C.tube_source, hR]
  have hTube (z : Circle × Euc (n + 1)) (hz : z ∈ C.tube.source) :
      σ (C'.tube z) = τ (C.tube z) := by
    obtain ⟨x, hx, he⟩ := hCoord z hz
    rw [he, hLeft, hx]
  refine ⟨C', σ, hR, hσ, hLeft, hRight, hCoord, ?_, ?_, ?_, hTarget, hCore⟩
  · intro p v hv
    have hs : (p, v) ∈ C.tube.source := C.tube_source.symm ▸
      ⟨mem_univ _, mem_ball_zero_iff.mpr (hv.trans_lt hd)⟩
    exact (hTube (p, v) hs).trans (hRadius p v hv)
  · intro s hs
    ext y
    constructor
    · intro hy
      rcases S.cover y with ⟨x, rfl⟩ | hy'
      · have hx : τ x.val < s := (hLeft x) ▸ (show σ (S.exterior x) < s from hy)
        obtain ⟨z, hz, he⟩ := (hBelow s hs) ▸ (show x.val ∈ τ ⁻¹' Iio s from hx)
        have hz' : z ∈ C.tube.source := C.tube_source.symm ▸
          ⟨hz.1, ball_subset_ball (hs.trans hd.le) hz.2⟩
        obtain ⟨x', hx', hT⟩ := hCoord z hz'
        exact ⟨z, hz, hT.trans (congrArg S.exterior (Subtype.ext (hx'.trans he)))⟩
      · obtain ⟨i, y', rfl⟩ := mem_iUnion.mp hy'
        change σ (S.cap i y') < s at hy
        rw [hRight] at hy
        exact (hs.not_gt hy).elim
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ C.tube.source := C.tube_source.symm ▸
        ⟨hz.1, ball_subset_ball (hs.trans hd.le) hz.2⟩
      change σ (C'.tube z) < s
      rw [hTube z hz']
      exact show C.tube z ∈ τ ⁻¹' Iio s from (hBelow s hs).symm ▸ mem_image_of_mem C.tube hz
  · intro y hy
    rcases S.cover y with ⟨x, rfl⟩ | hy'
    · rw [hLeft]
      exact hτOff (fun h => hy (hTarget.symm ▸ ⟨x, h, rfl⟩))
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.mp hy'
      exact hRight i z

end FramedCircleFamilySurgeryCover

end

end Uniruledness.AbelianCover
