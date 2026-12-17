import Uniruledness.AbelianCover.CubePrismBoundaryPasting
import Uniruledness.AbelianCover.RelativeCubeFromHomotopySurjectivity
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-! A homotopy of pairs whose lifted boundary goes forward and then
backward can be replaced by a homotopy fixing the boundary, via
homotopy extension on the cube prism. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped unitInterval Topology

noncomputable section

variable {ι A X : Type*} [Fintype ι] [TopologicalSpace A] [TopologicalSpace X]

private abbrev B := Cube.boundary ι

private def homotopyCurryPath {Y : Type*} [TopologicalSpace Y] {a b : C(Y, A)}
    (H : a.Homotopy b) : Path a b where
  toFun := H.curry
  continuous_toFun := H.curry.continuous
  source' := H.curry_zero
  target' := H.curry_one

private theorem homotopyCurryPath_backtrack_apply {Y : Type*} [TopologicalSpace Y] {a b : C(Y, A)}
    (H : a.Homotopy b) (t : I) (z : Y) :
    (homotopyCurryPath H |>.trans (homotopyCurryPath H).symm) t z = (H.trans H.symm) (t, z) := by
  rw [Path.trans_apply, ContinuousMap.Homotopy.trans_apply]
  split_ifs <;> rfl

set_option maxHeartbeats 4400000 in
/-- When the boundary track of a cube homotopy is a backtracking
path, there is a homotopy between its ends fixing the boundary. -/
theorem cube_homotopicRel_of_lifted_boundary_backtrack
    (i : C(A, X)) {f g : C(I^ι, X)} {b c : C(B, A)}
    (K : f.Homotopy g) (L : b.Homotopy c)
    (hK : ∀ t (z : B), K (t, z.val) = i ((L.trans L.symm) (t, z))) :
    f.HomotopicRel g (Cube.boundary ι) := by
  letI : CompactSpace (↑(B (ι := ι)) : Type _) :=
    isCompact_iff_compactSpace.mp (isClosed_cubeBoundary.isCompact : IsCompact (B (ι := ι)))
  let p := homotopyCurryPath L
  obtain ⟨H⟩ := Path.Homotopic.trans_symm p
  let W : C(I × (I × B), X) :=
    ⟨fun q => i (H (q.1, q.2.1) q.2.2), i.continuous.comp (continuous_eval.comp
      ((H.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)))⟩
  have hF (z : B) : f z.val = i (b z) := by
    exact (K.apply_zero z.val).symm.trans ((hK 0 z).trans (congrArg i ((L.trans L.symm).apply_zero z)))
  have hG (z : B) : g z.val = i (b z) := by
    exact (K.apply_one z.val).symm.trans ((hK 1 z).trans (congrArg i ((L.trans L.symm).apply_one z)))
  have hW₀ (t : I) (z : B) : W (t, (0, z)) = f z.val :=
    (congrArg (fun h : C(B, A) => i (h z)) (H.source t)).trans (hF z).symm
  have hW₁ (t : I) (z : B) : W (t, (1, z)) = g z.val :=
    (congrArg (fun h : C(B, A) => i (h z)) (H.target t)).trans (hG z).symm
  obtain ⟨B', hBottom, hTop, hSide⟩ := exists_cube_prism_boundary_pasting f g W hW₀ hW₁
  have hInit (z : cubePrismBoundary ι) : B' (0, z) = K z.val := by
    let p := z.val
    rcases z.property with hz | hz | hz
    · have he : z = (⟨(0, p.2), Or.inl rfl⟩ : cubePrismBoundary ι) := Subtype.ext (Prod.ext hz rfl)
      rw [he, hBottom]
      exact (K.apply_zero p.2).symm
    · have he : z = (⟨(1, p.2), Or.inr (Or.inl rfl)⟩ : cubePrismBoundary ι) :=
        Subtype.ext (Prod.ext hz rfl)
      rw [he, hTop]
      exact (K.apply_one p.2).symm
    · let z' : B := ⟨p.2, hz⟩
      have h : W (0, (p.1, z')) = K p := by
        change i (H (0, p.1) z') = K p
        have he : H (0, p.1) z' = (L.trans L.symm) (p.1, z') :=
          (congrArg (fun h : C(B, A) => h z') (H.apply_zero p.1)).trans
            (homotopyCurryPath_backtrack_apply L p.1 z')
        exact (congrArg i he).trans (hK p.1 z').symm
      exact (hSide 0 p.1 z').trans h
  obtain ⟨F, _, hExt⟩ := exists_cube_prism_boundary_homotopy_extension ι K.toContinuousMap B' hInit
  refine ⟨{ toFun := fun z => F (1, z)
            continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro z
    exact (hExt 1 ⟨(0, z), Or.inl rfl⟩).trans (hBottom 1 z)
  · intro z
    exact (hExt 1 ⟨(1, z), Or.inr (Or.inl rfl)⟩).trans (hTop 1 z)
  · intro t z hz
    let z' : B := ⟨z, hz⟩
    have h : W (1, (t, z')) = f z := by
      change i (H (1, t) z') = f z
      rw [H.apply_one]
      exact (hF z').symm
    exact (hExt 1 ⟨(t, z), Or.inr (Or.inr hz)⟩).trans ((hSide 1 t z').trans h)

set_option maxHeartbeats 4700000 in
/-- Extend the reverse boundary homotopy on the incoming side,
then remove the boundary backtracking. This gives a deformation
into the incoming image which fixes the original boundary. -/
theorem exists_cube_homotopicRel_into_image_of_lifted_pair_homotopy
    (i : C(A, X)) {f : C(I^ι, X)} {g : C(I^ι, A)} {b : C(B, A)}
    (K : f.Homotopy (i.comp g))
    (L : b.Homotopy (g.comp ⟨Subtype.val, continuous_subtype_val⟩))
    (hK : ∀ t (z : B), K (t, z.val) = i (L (t, z))) :
    ∃ g₀ : C(I^ι, A), (∀ z : B, g₀ z.val = b z) ∧
      f.HomotopicRel (i.comp g₀) (Cube.boundary ι) := by
  obtain ⟨F, hF₀, hF⟩ := exists_cube_boundary_homotopy_extension ι g L.symm.toContinuousMap L.symm.apply_zero
  let g₀ : C(I^ι, A) := F.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩
  have hg₀ (z : B) : g₀ z.val = b z := (hF 1 z).trans (L.symm.apply_one z)
  let H : g.Homotopy g₀ :=
    { toFun := F
      continuous_toFun := F.continuous
      map_zero_left := hF₀
      map_one_left := fun _ => rfl }
  have hEq : g₀.comp ⟨Subtype.val, continuous_subtype_val⟩ = b := ContinuousMap.ext hg₀
  let K' := K.trans ((ContinuousMap.Homotopy.refl i).comp H)
  have hK' (t : I) (z : B) : K' (t, z.val) = i ((L.trans L.symm) (t, z)) := by
    change (K.trans ((ContinuousMap.Homotopy.refl i).comp H)) (t, z.val) = i ((L.trans L.symm) (t, z))
    rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hK _ z
    · exact congrArg i (hF _ z)
  exact ⟨g₀, hg₀, cube_homotopicRel_of_lifted_boundary_backtrack i K' L hK'⟩

/-- A disk with a contracting lifted boundary can be deformed
relative to its entire boundary into the incoming space when the
corresponding absolute homotopy group map is surjective. -/
theorem exists_cube_homotopicRel_into_image_of_homotopyGroup_surjective [DecidableEq ι] [Nonempty ι]
    (i : C(A, X)) (a : A)
    (hSurj : Surjective (homotopyGroupInducedMap (N := ι) (x := a) i rfl))
    (f : C(I^ι, X)) (b : C(B, A))
    (hBoundary : ∀ z : B, f z.val = i (b z))
    (H : b.Homotopy (ContinuousMap.const _ a)) :
    ∃ g : C(I^ι, A), (∀ z : B, g z.val = b z) ∧ f.HomotopicRel (i.comp g) (Cube.boundary ι) := by
  obtain ⟨_, K, L, hK⟩ := exists_cube_pair_homotopy_with_lift_of_homotopyGroup_surjective i a hSurj f b hBoundary H
  exact exists_cube_homotopicRel_into_image_of_lifted_pair_homotopy i K L hK

end

end Uniruledness.AbelianCover
