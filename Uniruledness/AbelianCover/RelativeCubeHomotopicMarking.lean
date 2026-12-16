import Uniruledness.AbelianCover.RelativeCubeFixedBoundary

/-! Deformation of disks with fixed boundary depends only
on the homotopy class of the incoming marking. -/

namespace Uniruledness.AbelianCover

open Function Set Topology ContinuousMap
open scoped unitInterval Topology

noncomputable section

variable {ι A X : Type*} [Fintype ι] [TopologicalSpace A] [TopologicalSpace X]

private abbrev B := Cube.boundary ι

set_option maxHeartbeats 6500000 in
/-- A marking homotopy transfers the property of deforming
every relative cube into the marked image, fixing its entire
boundary pointwise. -/
theorem cube_homotopicRel_into_image_of_homotopic_marking
    {i₀ i₁ : C(A, X)} (H : i₀.Homotopy i₁)
    (h₀ : ∀ (f : C(I^ι, X)) (b : C(B (ι := ι), A)),
      (∀ z : B (ι := ι), f z.val = i₀ (b z)) →
      ∃ g : C(I^ι, A), (∀ z : B (ι := ι), g z.val = b z) ∧
        f.HomotopicRel (i₀.comp g) (Cube.boundary ι))
    (f : C(I^ι, X)) (b : C(B (ι := ι), A)) (hb : ∀ z : B (ι := ι), f z.val = i₁ (b z)) :
    ∃ g : C(I^ι, A), (∀ z : B (ι := ι), g z.val = b z) ∧
      f.HomotopicRel (i₁.comp g) (Cube.boundary ι) := by
  let L₀ : (i₀.comp b).Homotopy (i₁.comp b) := H.comp (Homotopy.refl b)
  obtain ⟨F, hF₀, hF⟩ := exists_cube_boundary_homotopy_extension ι f L₀.symm.toContinuousMap
    (fun z => (L₀.symm.apply_zero z).trans (hb z).symm)
  let f₀ : C(I^ι, X) := ⟨fun z => F (1, z), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let U : f.Homotopy f₀ := ⟨F, hF₀, fun _ => rfl⟩
  have hFEnd (z : B (ι := ι)) : f₀ z.val = i₀ (b z) :=
    (hF 1 z).trans (L₀.symm.apply_one z)
  obtain ⟨g, hg, ⟨G⟩⟩ := h₀ f₀ b hFEnd
  let J : (i₀.comp g).Homotopy (i₁.comp g) := H.comp (Homotopy.refl g)
  let K₀ := U.trans G.toHomotopy
  let K₁ := (Homotopy.refl (i₀.comp g)).trans J
  let K := K₀.trans K₁
  let L := L₀.symm.trans (Homotopy.refl (i₀.comp b))
  have hK₀ (t : I) (z : B (ι := ι)) : K₀ (t, z.val) = L (t, z) := by
    change (U.trans G.toHomotopy) (t, z.val) = (L₀.symm.trans (Homotopy.refl _)) (t, z)
    rw [Homotopy.trans_apply, Homotopy.trans_apply]
    split_ifs
    · exact hF _ z
    · exact (G.eq_fst _ z.property).trans (hFEnd z)
  have hK₁ (t : I) (z : B (ι := ι)) : K₁ (t, z.val) = L.symm (t, z) := by
    have hL : L.symm = (Homotopy.refl (i₀.comp b)).trans L₀ := by
      unfold L
      rw [Homotopy.symm_trans, Homotopy.symm_symm]
      congr 1
    rw [hL]
    change ((Homotopy.refl _).trans J) (t, z.val) = ((Homotopy.refl _).trans L₀) (t, z)
    rw [Homotopy.trans_apply, Homotopy.trans_apply]
    split_ifs
    · exact congrArg i₀ (hg z)
    · exact congrArg (fun x => H (_, x)) (hg z)
  refine ⟨g, hg, cube_homotopicRel_of_lifted_boundary_backtrack (ContinuousMap.id X) K L ?_⟩
  intro t z
  change (K₀.trans K₁) (t, z.val) = (L.trans L.symm) (t, z)
  rw [Homotopy.trans_apply, Homotopy.trans_apply]
  split_ifs
  · exact hK₀ _ z
  · exact hK₁ _ z

end

end Uniruledness.AbelianCover
