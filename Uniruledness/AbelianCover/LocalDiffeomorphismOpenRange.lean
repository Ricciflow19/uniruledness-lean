import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! An injective local diffeomorphism is a diffeomorphism onto its
open image. -/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

variable {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}

/-- An injective smooth local diffeomorphism is a smooth
diffeomorphism onto its open range. -/
def IsLocalDiffeomorph.diffeomorphToOpenRange {f : M → N}
    (hf : IsLocalDiffeomorph I J ∞ f) (hInj : Injective f) :
    M ≃ₘ^∞⟮I, J⟯ hf.image := by
  have hEmb : IsOpenEmbedding f := (isOpenEmbedding_iff_continuous_injective_isOpenMap).mpr
    ⟨hf.contMDiff.continuous, hInj, hf.isOpenMap⟩
  let D : M ≃ₜ hf.image := hEmb.isEmbedding.toHomeomorph
  have hD (x : M) : (D x).1 = f x := rfl
  refine
    { toEquiv := D.toEquiv
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff hf.image D).mp hf.contMDiff
      contMDiff_invFun := ?_ }
  intro y
  let x := D.symm y
  have hxy : f x = y.1 := congrArg Subtype.val (D.apply_symm_apply y)
  obtain ⟨A, hx, hA⟩ := hf x
  have hy : y.1 ∈ A.target := by
    rw [← hxy, hA hx]
    exact A.map_source hx
  have hInv : ContMDiffAt J I ∞ (fun z : hf.image => A.symm z.1) y :=
    (A.contMDiffOn_invFun.contMDiffAt (A.open_target.mem_nhds hy)).comp y contMDiff_subtype_val.contMDiffAt
  apply hInv.congr_of_eventuallyEq
  filter_upwards [continuous_subtype_val.continuousAt.eventually (A.open_target.eventually_mem hy)]
    with z hz
  change D.symm z = A.symm z.1
  apply hInj
  calc
    f (D.symm z) = z.1 := congrArg Subtype.val (D.apply_symm_apply z)
    _ = A (A.symm z.1) := (A.right_inv hz).symm
    _ = f (A.symm z.1) := (hA (A.map_target hz)).symm

end

end Uniruledness.AbelianCover
