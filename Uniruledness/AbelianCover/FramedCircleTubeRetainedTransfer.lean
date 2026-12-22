import Uniruledness.AbelianCover.DisjointFramedCircleTubes
import Uniruledness.AbelianCover.LocalDiffeomorphismOpenRange
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph

/-! Tubes disjoint from an interior surgery carry forward through
the smooth inclusion of the retained part. -/

namespace Uniruledness.AbelianCover

open Function Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n r : ℕ} {H W W' : Type} [TopologicalSpace H]
  [TopologicalSpace W] [ChartedSpace H W] [TopologicalSpace W'] [ChartedSpace H W']
  {J : ModelWithCorners ℝ (Euc n) H}

/-- Carry a surviving framed tube through a smooth open embedding
of the retained region, with exact control of its new target. -/
theorem exists_transferred_framed_interior_circle_tube_with_coordinates
    (C : FramedInteriorCircleTube J W r) (U : Opens W) (hU : C.tube.target ⊆ U)
    (j : U → W') (hj : IsLocalDiffeomorph J J ∞ j) (hEmb : IsOpenEmbedding j) :
    ∃ (C' : FramedInteriorCircleTube J W' r),
      C'.tube.target = j '' (Subtype.val ⁻¹' C.tube.target : Set U) ∧
      (∀ z : Circle, ∃ x : U, x.val = C.core z ∧ C'.core z = j x) ∧ C'.radius = C.radius ∧
      ∀ z ∈ C.tube.source, ∃ x : U, x.val = C.tube z ∧ C'.tube z = j x := by
  have hCore (z : Circle) : C.core z ∈ C.tube.target := by
    rw [← C.tube_core]
    exact C.tube.map_source (C.tube_source.symm ▸ ⟨mem_univ _, mem_ball_self C.radius_pos⟩)
  let z₀ : U := ⟨C.core 1, hU (hCore 1)⟩
  let D := IsLocalDiffeomorph.diffeomorphToOpenRange hj hEmb.injective
  let R : Opens W' := hj.image
  let i := opensInclusion_partialDiffeomorph (I := J) U ⟨z₀⟩
  let k := opensInclusion_partialDiffeomorph (I := J) R ⟨D z₀⟩
  let P := (i.symm.trans D.toPartialDiffeomorph).trans k
  let p := P.toOpenPartialHomeomorph
  have hi : i.target = (U : Set W) := Opens.openPartialHomeomorphSubtypeCoe_target U _
  have hp : p.source = (U : Set W) := by
    change (i.target ∩ i.symm ⁻¹' univ) ∩ (D ∘ i.symm) ⁻¹' univ = (U : Set W)
    rw [preimage_univ, preimage_univ, inter_univ, inter_univ, hi]
  have hpApply (x : U) : p x.val = j x := by
    have h := i.left_inv (show x ∈ i.source from mem_univ x)
    change (D (i.symm x.val)).val = j x
    change i.symm x.val = x at h
    rw [h]
    rfl
  let t := C.tube.trans p
  have hSrc : t.source = C.tube.source := by
    rw [OpenPartialHomeomorph.trans_source, hp]
    apply inter_eq_left.mpr
    intro z hz
    exact hU (C.tube.map_source hz)
  have hTarget : t.target = j '' (Subtype.val ⁻¹' C.tube.target : Set U) := by
    rw [← t.image_source_eq_target, hSrc]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨C.tube z, hU (C.tube.map_source hz)⟩, C.tube.map_source hz, (hpApply _).symm⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨C.tube.symm x.val, C.tube.map_target hx, ?_⟩
      change p (C.tube (C.tube.symm x.val)) = _
      rw [C.tube.right_inv hx, hpApply x]
  let g : C(Circle, W') :=
    ⟨fun z => j ⟨C.core z, hU (hCore z)⟩, hEmb.continuous.comp (C.core.continuous.subtype_mk _)⟩
  refine ⟨{ core := g, radius := C.radius, radius_pos := C.radius_pos, tube := t
            tube_source := hSrc.trans C.tube_source
            tube_core := ?_, interior := ?_, smooth := ?_, inv_smooth := ?_ }, hTarget,
    (fun z => ⟨⟨C.core z, hU (hCore z)⟩, rfl, rfl⟩), rfl, fun z hz =>
      ⟨⟨C.tube z, hU (C.tube.map_source hz)⟩, rfl,
        show p (C.tube z) = j ⟨C.tube z, hU (C.tube.map_source hz)⟩ from
          hpApply ⟨C.tube z, hU (C.tube.map_source hz)⟩⟩⟩
  · intro z
    change p (C.tube (z, 0)) = j ⟨C.core z, hU (hCore z)⟩
    rw [C.tube_core]
    exact hpApply ⟨C.core z, hU (hCore z)⟩
  · rw [hTarget]
    rintro _ ⟨x, hx, rfl⟩
    exact ((hj x).isInteriorPoint_iff (by simp)).mp
      (((isLocalDiffeomorph_opensInclusion (I := J) U x).isInteriorPoint_iff (by simp)).mpr
        (C.interior hx))
  · change ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, Euc r)) J ∞ (p ∘ C.tube) t.source
    rw [hSrc]
    exact P.contMDiffOn_toFun.comp C.smooth (fun z hz => hp.symm ▸ hU (C.tube.map_source hz))
  · change ContMDiffOn J ((𝓡 1).prod 𝓘(ℝ, Euc r)) ∞ (C.tube.symm ∘ p.symm) t.target
    have hT : t.target ⊆ p.target := by rw [OpenPartialHomeomorph.trans_target]; exact inter_subset_left
    exact C.inv_smooth.comp (P.contMDiffOn_invFun.mono hT) (fun _ hy => hy.2)

/-- Transport a surviving framed circle to the retained open image. -/
theorem exists_transferred_framed_interior_circle_tube
    (C : FramedInteriorCircleTube J W r) (U : Opens W) (hU : C.tube.target ⊆ U)
    (j : U → W') (hj : IsLocalDiffeomorph J J ∞ j) (hEmb : IsOpenEmbedding j) :
    ∃ (C' : FramedInteriorCircleTube J W' r),
      C'.tube.target = j '' (Subtype.val ⁻¹' C.tube.target : Set U) ∧
      ∀ z : Circle, ∃ x : U, x.val = C.core z ∧ C'.core z = j x := by
  obtain ⟨C', hTarget, hCore, _, _⟩ :=
    exists_transferred_framed_interior_circle_tube_with_coordinates C U hU j hj hEmb
  exact ⟨C', hTarget, hCore⟩

end

end Uniruledness.AbelianCover
