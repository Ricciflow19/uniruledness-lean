import Uniruledness.AbelianCover.CubeBoundaryHomotopyExtension
import Uniruledness.AbelianCover.HomotopyGroupInducedMap

/-! A cube with boundary in an incoming subspace can be moved
entirely into that subspace when its lifted boundary contracts and
the incoming map surjects on the relevant absolute homotopy group. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped unitInterval Topology.Homotopy

noncomputable section

variable {ι A X : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [TopologicalSpace A] [TopologicalSpace X]

/-- Extend a contraction of the lifted boundary, then use
surjectivity of the induced homotopy group map to move the
resulting based cube into the incoming space. Throughout the
homotopy, the boundary remains in the incoming image. -/
theorem exists_cube_pair_homotopy_with_lift_of_homotopyGroup_surjective
    (i : C(A, X)) (a : A)
    (hSurj : Surjective (homotopyGroupInducedMap (N := ι) (x := a) i rfl))
    (f : C(I^ι, X)) (b : C(Cube.boundary ι, A))
    (hBoundary : ∀ z : Cube.boundary ι, f z.val = i (b z))
    (H : b.Homotopy (ContinuousMap.const _ a)) :
    ∃ (g : C(I^ι, A)) (K : f.Homotopy (i.comp g))
      (L : b.Homotopy (g.comp ⟨Subtype.val, continuous_subtype_val⟩)),
      ∀ t (z : Cube.boundary ι), K (t, z.val) = i (L (t, z)) := by
  let h := i.comp H.toContinuousMap
  have hInit (z : Cube.boundary ι) : h (0, z) = f z.val :=
    (congrArg i (H.apply_zero z)).trans (hBoundary z).symm
  obtain ⟨F, hF₀, hF⟩ := exists_cube_boundary_homotopy_extension ι f h hInit
  let f₁ : C(I^ι, X) :=
    F.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩
  have hf₁ (z : I^ι) (hz : z ∈ Cube.boundary ι) : f₁ z = i a :=
    (hF 1 ⟨z, hz⟩).trans (congrArg i (H.apply_one ⟨z, hz⟩))
  let p : GenLoop ι X (i a) := ⟨f₁, hf₁⟩
  obtain ⟨u, hu⟩ := hSurj (show HomotopyGroup ι X (i a) from Quotient.mk'' p)
  obtain ⟨q, hq⟩ := Quotient.exists_rep u
  have hEq := hu
  rw [← hq, homotopyGroupInducedMap_mk] at hEq
  let q' : GenLoop ι X (i a) :=
    ⟨i.comp q.val, fun z hz => congrArg i (GenLoop.boundary q z hz)⟩
  have hHom : GenLoop.Homotopic q' p := Quotient.exact hEq
  let H₁ : f.Homotopy f₁ :=
    { toFun := F
      continuous_toFun := F.continuous
      map_zero_left := hF₀
      map_one_left := fun _ => rfl }
  let H₂ : f₁.HomotopyRel (i.comp q.val) (Cube.boundary ι) := hHom.some.symm
  let c : C(Cube.boundary ι, A) := ContinuousMap.const _ a
  have hLast : c = q.val.comp ⟨Subtype.val, continuous_subtype_val⟩ :=
    ContinuousMap.ext fun z => (GenLoop.boundary q z.val z.property).symm
  let L₂ := (ContinuousMap.Homotopy.refl c).cast rfl hLast
  refine ⟨q.val, H₁.trans H₂.toHomotopy, H.trans L₂, ?_⟩
  intro t z
  rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hF _ z
  · exact (H₂.prop _ z.val z.property).trans (hf₁ z.val z.property)

/-- A lifted boundary contraction and surjectivity of the
absolute homotopy map give a homotopy through maps of pairs to
a cube lying in the incoming image. -/
theorem exists_cube_pair_homotopy_into_image_of_homotopyGroup_surjective
    (i : C(A, X)) (a : A)
    (hSurj : Surjective (homotopyGroupInducedMap (N := ι) (x := a) i rfl))
    (f : C(I^ι, X)) (b : C(Cube.boundary ι, A))
    (hBoundary : ∀ z : Cube.boundary ι, f z.val = i (b z))
    (H : b.Homotopy (ContinuousMap.const _ a)) :
    ∃ (g : C(I^ι, A)) (K : f.Homotopy (i.comp g)),
      ∀ t (z : Cube.boundary ι), K (t, z.val) ∈ range i := by
  obtain ⟨g, K, L, hL⟩ :=
    exists_cube_pair_homotopy_with_lift_of_homotopyGroup_surjective i a hSurj f b hBoundary H
  exact ⟨g, K, fun t z => ⟨L (t, z), (hL t z).symm⟩⟩

end

end Uniruledness.AbelianCover
