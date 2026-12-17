import Uniruledness.AbelianCover.FramedCircleTubeRetainedTransfer
import Uniruledness.AbelianCover.FramedSurgeryRadialCutoff
import Uniruledness.AbelianCover.OpenOverlapContinuousMap

/-! A tube disjoint from a surgery annulus keeps its radial cutoff
when transferred through the retained piece. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {H W C : Type} [TopologicalSpace H] [TopologicalSpace W] [TopologicalSpace C]
  [ChartedSpace H W] [T2Space W] {d r : ℕ} {J : ModelWithCorners ℝ (Euc d) H}

set_option maxHeartbeats 8300000 in
/-- The transferred framing retains every tube coordinate. Its
radial cutoff agrees with the original on the retained region and
is constant on the attached cap. -/
theorem exists_transferred_framed_circle_tube_with_prescribed_radial_cutoff
    (F : FramedInteriorCircleTube J W r) (U : Opens W)
    (hU : F.tube.target ⊆ U) (e : OpenPartialHomeomorph U C)
    [ChartedSpace H (OpenOverlapGlue e)]
    (hL : IsLocalDiffeomorph J J ∞ (openOverlapGlueInl e))
    (hDisj : ∀ x ∈ e.source, x.val ∉ F.tube.target)
    {b : ℝ} (hb : b < F.radius)
    (ρ : W → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (F.tube (p, v)) = ‖v‖)
    (hBelow : ∀ a ≤ b, ρ ⁻¹' Iio a = F.tube '' (univ ×ˢ ball (0 : Euc r) a))
    (hOff : EqOn ρ (fun _ => b) F.tube.targetᶜ) :
    ∃ (F' : FramedInteriorCircleTube J (OpenOverlapGlue e) r) (σ : OpenOverlapGlue e → ℝ),
      F'.radius = F.radius ∧ Continuous σ ∧
      (∀ x : U, σ (openOverlapGlueInl e x) = ρ x.val) ∧
      (∀ y : C, σ (openOverlapGlueInr e y) = b) ∧
      (∀ z ∈ F.tube.source, ∃ x : U, x.val = F.tube z ∧ F'.tube z = openOverlapGlueInl e x) ∧
      (∀ p v, ‖v‖ ≤ b → ρ (F.tube (p, v)) = ‖v‖ ∧ σ (F'.tube (p, v)) = ‖v‖) ∧
      ∀ a ≤ b, ρ ⁻¹' Iio a = F.tube '' (univ ×ˢ ball (0 : Euc r) a) ∧
        σ ⁻¹' Iio a = F'.tube '' (univ ×ˢ ball (0 : Euc r) a) := by
  let j := openOverlapGlueInl e
  let k := openOverlapGlueInr e
  obtain ⟨F', _, _, hRad, hCoordinates⟩ := exists_transferred_framed_interior_circle_tube_with_coordinates
    F U hU j hL (openOverlapGlueInl_isOpenEmbedding e)
  let f : C(U, ℝ) := ⟨ρ ∘ Subtype.val, hρ.comp continuous_subtype_val⟩
  let g : C(C, ℝ) := ContinuousMap.const C b
  obtain ⟨σ, hJ, hK⟩ := openOverlapGlue_exists_continuousMap e f g (fun x hx => hOff (hDisj x hx))
  have hS : F'.tube.source = F.tube.source := by rw [F'.tube_source, F.tube_source, hRad]
  have hTube (z : Circle × Euc r) (hz : z ∈ F.tube.source) : σ (F'.tube z) = ρ (F.tube z) := by
    obtain ⟨x, hx, he⟩ := hCoordinates z hz
    rw [he, hJ, show f x = ρ x.val from rfl, hx]
  refine ⟨F', σ, hRad, σ.continuous, hJ, hK, hCoordinates, ?_, ?_⟩
  · intro p v hv
    have hS' : (p, v) ∈ F.tube.source := F.tube_source.symm ▸
      ⟨mem_univ _, mem_ball_zero_iff.mpr (hv.trans_lt hb)⟩
    exact ⟨hRadius p v hv, (hTube (p, v) hS').trans (hRadius p v hv)⟩
  · intro a ha
    refine ⟨hBelow a ha, ?_⟩
    ext y
    constructor
    · intro hy
      rcases openOverlapGlue_cover e y with ⟨x, rfl⟩ | ⟨z, rfl⟩
      · have hx : ρ x.val < a := by
          change σ (j x) < a at hy
          rw [hJ] at hy
          exact hy
        obtain ⟨v, hv, he⟩ := (hBelow a ha) ▸ (show x.val ∈ ρ ⁻¹' Iio a from hx)
        have hvS : v ∈ F.tube.source := F.tube_source.symm ▸
          ⟨hv.1, ball_subset_ball (ha.trans hb.le) hv.2⟩
        obtain ⟨x', hx', hT⟩ := hCoordinates v hvS
        have hEq : x' = x := Subtype.ext (hx'.trans he)
        exact ⟨v, hv, hT.trans (congrArg j hEq)⟩
      · change σ (k z) < a at hy
        rw [hK] at hy
        exact (ha.not_gt hy).elim
    · rintro ⟨z, hz, rfl⟩
      have hzS : z ∈ F.tube.source := F.tube_source.symm ▸
        ⟨hz.1, ball_subset_ball (ha.trans hb.le) hz.2⟩
      change σ (F'.tube z) < a
      rw [hTube z hzS]
      exact (show F.tube z ∈ ρ ⁻¹' Iio a from (hBelow a ha).symm ▸ (mem_image_of_mem F.tube hz))

/-- Choose a radial cutoff for a tube disjoint from the overlap,
then transfer it to the new manifold with the same tube coordinates. -/
theorem exists_transferred_framed_circle_tube_with_radial_cutoff
    (F : FramedInteriorCircleTube J W r) (U : Opens W)
    (hU : F.tube.target ⊆ U) (e : OpenPartialHomeomorph U C)
    [ChartedSpace H (OpenOverlapGlue e)]
    (hL : IsLocalDiffeomorph J J ∞ (openOverlapGlueInl e))
    (hDisj : ∀ x ∈ e.source, x.val ∉ F.tube.target)
    {b : ℝ} (hb : b < F.radius) :
    ∃ (F' : FramedInteriorCircleTube J (OpenOverlapGlue e) r) (ρ : W → ℝ) (σ : OpenOverlapGlue e → ℝ),
      F'.radius = F.radius ∧ Continuous ρ ∧ Continuous σ ∧
      (∀ x : U, σ (openOverlapGlueInl e x) = ρ x.val) ∧
      (∀ y : C, σ (openOverlapGlueInr e y) = b) ∧
      (∀ z ∈ F.tube.source, ∃ x : U, x.val = F.tube z ∧ F'.tube z = openOverlapGlueInl e x) ∧
      (∀ p v, ‖v‖ ≤ b → ρ (F.tube (p, v)) = ‖v‖ ∧ σ (F'.tube (p, v)) = ‖v‖) ∧
      ∀ a ≤ b, ρ ⁻¹' Iio a = F.tube '' (univ ×ˢ ball (0 : Euc r) a) ∧
        σ ⁻¹' Iio a = F'.tube '' (univ ×ˢ ball (0 : Euc r) a) := by
  obtain ⟨ρ, hρ, hRadius, hBelow, hOff⟩ := exists_framedTube_radial_cutoff_constant_outside
    F.tube F.tube_source hb
  obtain ⟨F', σ, hRad, hσ, hJ, hK, hCoords, hRadEq, hCuts⟩ :=
    exists_transferred_framed_circle_tube_with_prescribed_radial_cutoff
      F U hU e hL hDisj hb ρ hρ hRadius hBelow hOff
  exact ⟨F', ρ, σ, hRad, hρ, hσ, hJ, hK, hCoords, hRadEq, hCuts⟩

end

end Uniruledness.AbelianCover
