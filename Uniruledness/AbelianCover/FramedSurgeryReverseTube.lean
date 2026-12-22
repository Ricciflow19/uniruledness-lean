import Uniruledness.AbelianCover.OpenOverlapContinuousMap
import Uniruledness.AbelianCover.FramedSurgeryCapTopology

/-! A surgery cap is itself a framed tube. Its radial coordinate
extends across the overlap to the retained piece. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology

noncomputable section

universe u

variable {E V W : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [TopologicalSpace W]

private abbrev Sphere (E : Type u) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev Cap (b : ℝ) := {z : E × Sphere V | ‖z.1‖ < b}

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The retained piece is the radial exterior of the core of the
new cap. At every smaller radius the new tube has the same radial
description as an original framed tube. -/
theorem framedSurgery_exists_reverse_tube (ρ : W → ℝ) (hρ : Continuous ρ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (q₀ : Sphere V)
    (e : OpenPartialHomeomorph {w : W | a < ρ w} (Cap (E := E) (V := V) b))
    (hSource : e.source = {x | ρ x.val < b}) (hTarget : e.target = {y | a < ‖y.val.1‖})
    (hOverlap : ∀ x ∈ e.source, ρ x.val = ‖(e x).val.1‖) :
    ∃ (R : C(OpenOverlapGlue e, ℝ)) (tube : OpenPartialHomeomorph (Sphere V × E) (OpenOverlapGlue e)),
      (∀ x, R (openOverlapGlueInl e x) = ρ x.val) ∧
      range (openOverlapGlueInl e) = {z | a < R z} ∧
      tube.source = univ ×ˢ ball (0 : E) b ∧
      (∀ q v, ‖v‖ < b → R (tube (q, v)) = ‖v‖) ∧
      (∀ d < b, R ⁻¹' Iio d = tube '' (univ ×ˢ ball (0 : E) d)) := by
  let A := {w : W | a < ρ w}
  let B := Cap (E := E) (V := V) b
  let i := openOverlapGlueInl e
  let j := openOverlapGlueInr e
  have hb := ha.trans hab
  let : Nonempty B := ⟨⟨(0, q₀), by change ‖(0 : E)‖ < b; rwa [norm_zero]⟩⟩
  let rLeft : C(A, ℝ) := ⟨fun x => ρ x.val, hρ.comp continuous_subtype_val⟩
  let rRight : C(B, ℝ) := ⟨fun y => ‖y.val.1‖, (continuous_fst.comp continuous_subtype_val).norm⟩
  obtain ⟨R, hLeft, hRight⟩ := openOverlapGlue_exists_continuousMap e rLeft rRight hOverlap
  let flip (x : B) : Sphere V × E := (x.val.2, x.val.1)
  have hSub : IsOpenEmbedding (Subtype.val : B → E × Sphere V) :=
    (isOpen_lt continuous_fst.norm continuous_const).isOpenEmbedding_subtypeVal
  have hFlip : IsOpenEmbedding flip := (Homeomorph.prodComm E (Sphere V)).isOpenEmbedding.comp hSub
  let T := hFlip.toOpenPartialHomeomorph flip
  let J := (openOverlapGlueInr_isOpenEmbedding e).toOpenPartialHomeomorph j
  let tube := T.symm.trans J
  have hT : T.target = univ ×ˢ ball (0 : E) b := by
    rw [show T.target = range flip from hFlip.toOpenPartialHomeomorph_target flip]
    ext ⟨q, v⟩
    constructor
    · rintro ⟨w, hw⟩
      have hv : w.val.1 = v := congrArg Prod.snd hw
      exact ⟨mem_univ _, mem_ball.mpr (by rw [dist_zero_right, ← hv]; exact w.property)⟩
    · intro hv
      exact ⟨⟨(v, q), by change ‖v‖ < b; simpa only [mem_ball, dist_zero_right] using hv.2⟩, rfl⟩
  have hTube : tube.source = univ ×ˢ ball (0 : E) b := by
    rw [show tube = T.symm.trans J from rfl, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source,
      show J.source = univ from (openOverlapGlueInr_isOpenEmbedding e).toOpenPartialHomeomorph_source j,
      preimage_univ, inter_univ, hT]
  have hApply (q : Sphere V) (v : E) (hv : ‖v‖ < b) :
      tube (q, v) = j ⟨(v, q), hv⟩ := by
    change J (T.symm (flip ⟨(v, q), hv⟩)) = j ⟨(v, q), hv⟩
    rw [show T.symm (flip ⟨(v, q), hv⟩) = ⟨(v, q), hv⟩ from
      hFlip.toOpenPartialHomeomorph_left_inv flip]
    exact congrFun ((openOverlapGlueInr_isOpenEmbedding e).toOpenPartialHomeomorph_apply j) _
  have hRange : range i = {z | a < R z} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      rw [mem_ofPred_eq, hLeft x]
      exact x.property
    · intro hz
      rcases openOverlapGlue_cover e z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact mem_range_self x
      · have hy : y ∈ e.target := by
          rw [hTarget]
          change a < R (j y) at hz
          rwa [hRight y] at hz
        exact ⟨e.symm y, (openOverlapGlueInl_eq_inr_iff e _ _).mpr ⟨e.map_target hy, e.right_inv hy⟩⟩
  have hTubeR (q : Sphere V) (v : E) (hv : ‖v‖ < b) : R (tube (q, v)) = ‖v‖ := by
    rw [hApply q v hv, hRight]
    rfl
  refine ⟨R, tube, hLeft, hRange, hTube, hTubeR, fun d hd => ?_⟩
  ext z
  constructor
  · intro hz
    rcases openOverlapGlue_cover e z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have hx : ρ x.val < d := by
        change R (i x) < d at hz
        rwa [hLeft x] at hz
      have hx' : x ∈ e.source := hSource.symm ▸ hx.trans hd
      have hmv : ‖(e x).val.1‖ < d := by rwa [← hOverlap x hx']
      refine ⟨((e x).val.2, (e x).val.1), ⟨mem_univ _, ?_⟩, ?_⟩
      · simpa only [mem_ball, dist_zero_right] using hmv
      · rw [hApply _ _ (hmv.trans hd)]
        exact ((openOverlapGlueInl_eq_inr_iff e x (e x)).mpr ⟨hx', rfl⟩).symm
    · have hy : ‖y.val.1‖ < d := by
        change R (j y) < d at hz
        rwa [hRight y] at hz
      refine ⟨(y.val.2, y.val.1), ⟨mem_univ _, ?_⟩, ?_⟩
      · simpa only [mem_ball, dist_zero_right] using hy
      · rw [hApply _ _ (hy.trans hd)]
  · rintro ⟨⟨q, v⟩, hv, rfl⟩
    have h : ‖v‖ < d := by simpa only [mem_ball, dist_zero_right] using hv.2
    change R (tube (q, v)) < d
    rwa [hTubeR _ _ (h.trans hd)]

end

end Uniruledness.AbelianCover
