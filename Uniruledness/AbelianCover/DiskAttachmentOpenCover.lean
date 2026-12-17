import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Homeomorph.Lemmas

/-! An embedded disk attached along its sphere has an open
cover by its interior and the complement of a smaller disk. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [TopologicalSpace M]

/-- The space formed by adjoining the disk image to the lower set. -/
def diskAttachmentCarrier {R : ℝ} (L : Set M) (e : C(closedBall (0 : E) R, M)) : Set M :=
  L ∪ range e

/-- The part of the attached space outside the closed inner disk. -/
def diskAttachmentExterior {R : ℝ} (L : Set M) (e : C(closedBall (0 : E) R, M)) (r : ℝ) :
    Set (diskAttachmentCarrier L e) :=
  (Subtype.val ⁻¹' (e '' {v : closedBall (0 : E) R | ‖v.val‖ ≤ r}))ᶜ

/-- The part occupied by the interior of the attached disk. -/
def diskAttachmentInterior {R : ℝ} (L : Set M) (e : C(closedBall (0 : E) R, M)) :
    Set (diskAttachmentCarrier L e) := (Subtype.val ⁻¹' L)ᶜ

private theorem diskAttachment_preimage_interior_iff {R : ℝ}
    (L : Set M) (e : C(closedBall (0 : E) R, M))
    (hL : ∀ v : closedBall (0 : E) R, e v ∈ L ↔ v.val ∈ sphere 0 R) (v : closedBall (0 : E) R) :
    e v ∉ L ↔ ‖v.val‖ < R := by
  rw [hL, mem_sphere_zero_iff_norm]
  exact ⟨fun h => (mem_closedBall_zero_iff.mp v.property).lt_of_ne h, ne_of_lt⟩

private theorem exists_diskAttachmentRegionHomeomorph {R : ℝ}
    (L : Set M) (e : C(closedBall (0 : E) R, M)) (hE : IsEmbedding e)
    (Q : Set E) (hQ : Q ⊆ closedBall 0 R) (V : Set (diskAttachmentCarrier L e))
    (hMatch : ∀ v : closedBall (0 : E) R, v.val ∈ Q ↔
      (⟨e v, Or.inr (mem_range_self _)⟩ : diskAttachmentCarrier L e) ∈ V)
    (hDisk : ∀ z ∈ V, z.val ∈ range e) :
    ∃ H : Q ≃ₜ V, ∀ x : Q, (H x).val.val = e ⟨x.val, hQ x.property⟩ := by
  let i (v : Q) : closedBall (0 : E) R := ⟨v.val, hQ v.property⟩
  let F (v : Q) : V := ⟨⟨e (i v), Or.inr (mem_range_self _)⟩, (hMatch (i v)).mp v.property⟩
  have hi : IsEmbedding i :=
    (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
      (show IsEmbedding (Subtype.val ∘ i) from IsEmbedding.subtypeVal)
  have hF : IsEmbedding F :=
    (IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)).mp
      (show IsEmbedding (e ∘ i) from hE.comp hi)
  refine ⟨hF.toHomeomorphOfSurjective ?_, fun _ => rfl⟩
  intro z
  obtain ⟨v, hv⟩ := hDisk z.val z.property
  have he : (⟨e v, Or.inr (mem_range_self _)⟩ : diskAttachmentCarrier L e) = z.val :=
    Subtype.ext hv
  have hvQ := (hMatch v).mpr (he.symm ▸ z.property)
  exact ⟨⟨v.val, hvQ⟩, Subtype.ext he⟩

/-- A smaller closed disk gives the exterior open set. Its
overlap with the interior is exactly the open annulus. -/
theorem diskAttachment_open_cover {R r : ℝ} (hr : r < R)
    (L : Set M) (hL₀ : IsClosed L) (e : C(closedBall (0 : E) R, M)) (hE : IsClosedEmbedding e)
    (hL : ∀ v : closedBall (0 : E) R, e v ∈ L ↔ v.val ∈ sphere 0 R) :
    let W := diskAttachmentCarrier L e
    let U := diskAttachmentExterior L e r
    let V := diskAttachmentInterior L e
    IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
      Nonempty (ball (0 : E) R ≃ₜ V) ∧
      ∃ Q : {v : E | ‖v‖ ∈ Ioo r R} ≃ₜ (U ∩ V : Set W), ∀ v,
        (Q v).val.val = e ⟨v.val, mem_closedBall_zero_iff.mpr v.property.2.le⟩ := by
  let W := diskAttachmentCarrier L e
  let U := diskAttachmentExterior L e r
  let V := diskAttachmentInterior L e
  have hU : IsOpen U :=
    ((hE.isClosedMap _ (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const)).preimage
      (show Continuous (Subtype.val : W → M) from continuous_subtype_val)).isOpen_compl
  have hV : IsOpen V := (hL₀.preimage continuous_subtype_val).isOpen_compl
  have hVdisk (z : W) (hz : z ∈ V) : z.val ∈ range e := z.property.resolve_left hz
  have hCover : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ V
    · exact Or.inr hz
    · left
      rintro ⟨v, hv, he⟩
      apply hz
      change z.val ∉ L
      rw [← he]
      exact (diskAttachment_preimage_interior_iff L e hL v).mpr (hv.trans_lt hr)
  refine ⟨hU, hV, hCover, ?_, ?_⟩
  · have hV' (v : closedBall (0 : E) R) :
        v.val ∈ ball (0 : E) R ↔ (⟨e v, Or.inr (mem_range_self _)⟩ : W) ∈ V :=
      (mem_ball_zero_iff (a := v.val)).trans (diskAttachment_preimage_interior_iff L e hL v).symm
    obtain ⟨H, _⟩ := exists_diskAttachmentRegionHomeomorph L e hE.isEmbedding _
      ball_subset_closedBall V hV' hVdisk
    exact ⟨H⟩
  · have hSub : {v : E | ‖v‖ ∈ Ioo r R} ⊆ closedBall 0 R :=
      fun _ h => mem_closedBall_zero_iff.mpr h.2.le
    refine exists_diskAttachmentRegionHomeomorph L e hE.isEmbedding _ hSub (U ∩ V) ?_
      (fun z hz => hVdisk z hz.2)
    intro v
    have hV' := diskAttachment_preimage_interior_iff L e hL v
    have hU' : (⟨e v, Or.inr (mem_range_self _)⟩ : W) ∈ U ↔ r < ‖v.val‖ := by
      change e v ∉ e '' {w : closedBall (0 : E) R | ‖w.val‖ ≤ r} ↔ r < ‖v.val‖
      rw [← not_le]
      exact not_congr ⟨fun ⟨w, hw, he⟩ => hE.injective he ▸ hw, fun hw => ⟨v, hw, rfl⟩⟩
    exact ⟨fun h => ⟨hU'.mpr h.1, hV'.mpr h.2⟩,
      fun h => ⟨hU'.mp h.1, hV'.mp h.2⟩⟩

end

end Uniruledness.AbelianCover
