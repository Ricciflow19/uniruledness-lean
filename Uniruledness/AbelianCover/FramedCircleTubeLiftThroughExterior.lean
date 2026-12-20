import Uniruledness.AbelianCover.FramedCircleTubeRetainedTransfer
import Uniruledness.AbelianCover.RelativeFramedLinkRepresentative

/-! A transported framing on a circle in the image of an open
exterior can be lifted back to the original manifold. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (d : ℕ) := 𝓘(ℝ, Euc d)

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
  {r : ℕ} [ChartedSpace (Euc (r + 1)) M] [ChartedSpace (Euc (r + 1)) W]

set_option maxHeartbeats 8500000 in
/-- If an aligned framed core lies in the smooth open image of the
retained exterior, restrict its framing and lift those precise
coordinates into the original manifold. The lifted tube remains
inside the prescribed original open set. -/
theorem exists_framedCircleTube_lift_through_open_exterior
    (U : Opens M) (j : U → W)
    (hj : IsLocalDiffeomorph (J (r + 1)) (J (r + 1)) ∞ j) (hEmb : IsOpenEmbedding j)
    (C : FramedInteriorCircleTube (J (r + 1)) W r)
    (g : C(Circle, U)) (hCore : ∀ p, C.core p = j (g p)) :
    ∃ (C' : FramedInteriorCircleTube (J (r + 1)) W r)
      (B : FramedInteriorCircleTube (J (r + 1)) M r),
      C'.core = C.core ∧ C'.radius < C.radius ∧
      ((C'.tube : Circle × Euc r → W) = C.tube) ∧
      B.radius = C'.radius ∧ B.tube.target ⊆ U ∧
      (∀ p, B.core p = (g p).val) ∧
      ∀ z ∈ B.tube.source, ∃ x : U, x.val = B.tube z ∧ j x = C'.tube z := by
  let R : Opens W := hj.image
  let D : U ≃ₘ^∞⟮J (r + 1), J (r + 1)⟯ R := IsLocalDiffeomorph.diffeomorphToOpenRange hj hEmb.injective
  have hR : range C.core ⊆ R := by
    rintro _ ⟨p, rfl⟩
    exact ⟨g p, (hCore p).symm⟩
  obtain ⟨C', hC, hRad, hSub, hGerm⟩ := C.exists_restriction_into_open R.isOpen hR
  let f : R → M := fun y => (D.symm y).val
  have hf : IsLocalDiffeomorph (J (r + 1)) (J (r + 1)) ∞ f := fun y =>
    (D.symm.isLocalDiffeomorph y).comp _ _ (isLocalDiffeomorph_opensInclusion (I := J (r + 1)) U (D.symm y))
  have hFEmb : IsOpenEmbedding f := U.isOpen.isOpenEmbedding_subtypeVal.comp D.symm.toHomeomorph.isOpenEmbedding
  obtain ⟨B, hTarget, hCoreB, hRadB, hCoords⟩ :=
    exists_transferred_framed_interior_circle_tube_with_coordinates C' R (hSub.trans inter_subset_right) f hf hFEmb
  have hU : B.tube.target ⊆ U := by
    rw [hTarget]
    rintro _ ⟨y, _, rfl⟩
    exact (D.symm y).property
  refine ⟨C', B, hC, hRad, hGerm, hRadB, hU, ?_, ?_⟩
  · intro p
    obtain ⟨y, hy, he⟩ := hCoreB p
    have hy' : y = D (g p) := Subtype.ext (hy.trans ((congrArg (fun h : C(Circle, W) => h p) hC).trans (hCore p)))
    rw [he, show f y = (D.symm y).val from rfl, hy', D.symm_apply_apply]
  · intro z hz
    have hz' : z ∈ C'.tube.source := by
      rw [B.tube_source, hRadB, ← C'.tube_source] at hz
      exact hz
    obtain ⟨y, hy, he⟩ := hCoords z hz'
    refine ⟨D.symm y, he.symm, ?_⟩
    exact (congrArg Subtype.val (D.apply_symm_apply y)).trans hy

end

end Uniruledness.AbelianCover
