import Uniruledness.AbelianCover.NormedLocalDiffeomorph
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Regular height provides a local product coordinate. -/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def scalarKernelProjection (L : E →L[ℝ] ℝ) (v : E) (hv : L v = 1) :
    E →L[ℝ] L.ker :=
  (ContinuousLinearMap.id ℝ E - L.smulRight v).codRestrict L.ker fun x => by
    change L (x - L x • v) = 0
    simp [hv]

private def scalarHeightSplit (L : E →L[ℝ] ℝ) (v : E) (hv : L v = 1) :
    E ≃L[ℝ] ℝ × L.ker where
  __ := (L.prod (scalarKernelProjection L v hv)).toLinearMap
  invFun := fun z => z.1 • v + (z.2 : E)
  left_inv x := by
    change L x • v + (x - L x • v) = x
    abel
  right_inv z := by
    have hz : L (z.2 : E) = 0 := z.2.property
    have hL : L (z.1 • v + (z.2 : E)) = z.1 := by simp [hv, hz]
    apply Prod.ext
    · exact hL
    · apply Subtype.ext
      change z.1 • v + (z.2 : E) - L (z.1 • v + (z.2 : E)) • v = _
      rw [hL]
      abel
  continuous_toFun := (L.prod (scalarKernelProjection L v hv)).continuous
  continuous_invFun := (continuous_fst.smul continuous_const).add (continuous_subtype_val.comp continuous_snd)

set_option maxHeartbeats 2000000 in
/-- Near a point with nonzero derivative, the function itself, shifted
by its value at the point, is the first coordinate of a smooth chart. -/
theorem exists_regularHeightChart (f : E → ℝ) {U : Set E} (hU : IsOpen U) (x : E) (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hRegular : fderiv ℝ f x ≠ 0) :
    let L := fderiv ℝ f x
    ∃ e : OpenPartialHomeomorph E (ℝ × L.ker),
      x ∈ e.source ∧ e x = 0 ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ y ∈ e.source, (e y).1 = f y - f x := by
  intro L
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.mp hRegular
  have hu' : L u ≠ 0 := hu
  let v := (L u)⁻¹ • u
  have hv : L v = 1 := by
    change L ((L u)⁻¹ • u) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu']
  let P := scalarKernelProjection L v hv
  let F (y : E) := (f y - f x, P (y - x))
  have hFn : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F y := by
    filter_upwards [hU.eventually_mem hx] with y hy
    have h1 := (hf.contDiffAt (hU.mem_nhds hy)).sub (contDiffAt_const (c := f x))
    have h2 : ContDiffAt ℝ ∞ (fun z => P (z - x)) y :=
      P.contDiff.contDiffAt.comp y (contDiffAt_id.sub (contDiffAt_const (c := x)))
    exact h1.prodMk h2
  have hF₀ : F x = 0 := by simp [F]
  have hD : HasFDerivAt F (scalarHeightSplit L v hv : E →L[ℝ] ℝ × L.ker) x := by
    have hDx : HasFDerivAt f L x :=
      ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hP : HasFDerivAt (fun y => P (y - x)) P x := by
      have hTranslation : HasFDerivAt (fun y : E => y - x) (ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).sub_const x
      change HasFDerivAt (P ∘ fun y : E => y - x) P x
      rw [← ContinuousLinearMap.comp_id P]
      exact P.hasFDerivAt.comp x hTranslation
    exact (hDx.sub_const (f x)).prodMk hP
  obtain ⟨e, he, hE, hSm, hInv⟩ := exists_normed_openLocalDiffeomorph F x (scalarHeightSplit L v hv) hFn hD
  let d := e.restrOpen U hU
  have hD : (d : E → ℝ × L.ker) = F := hE
  exact ⟨d, ⟨he, hx⟩, (congrFun hD x).trans hF₀, inter_subset_right,
    hSm.mono inter_subset_left, hInv.mono inter_subset_left, fun y _ => congrArg Prod.fst (congrFun hD y)⟩

end

end Uniruledness.AbelianCover
