import Uniruledness.AbelianCover.NormedLocalDiffeomorph
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Near a regular point of a smooth map, its fibers have
smooth coordinates given by the kernel of its differential. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

set_option maxHeartbeats 2800000 in
/-- A smooth map with surjective derivative is a coordinate
projection near the regular point. The remaining coordinates
lie in the kernel of the derivative at that point. -/
theorem exists_smooth_regularFiberChart
    (f : E → F) {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hOnto : Surjective (fderiv ℝ f x)) :
    let D := fderiv ℝ f x
    ∃ e : OpenPartialHomeomorph E (F × D.ker),
      x ∈ e.source ∧ e.source ⊆ U ∧ e x = (f x, 0) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ y ∈ e.source, (e y).1 = f y := by
  intro D
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨b, hb⟩ := D.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hOnto)
  let B : F →L[ℝ] E := ⟨b, b.continuous_of_finiteDimensional⟩
  have hB (w : F) : D (B w) = w := congrArg (fun L : F →ₗ[ℝ] F => L w) hb
  let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - B.comp D
  have hA (z : E) : A z ∈ D.ker := by
    change D (z - B (D z)) = 0
    rw [map_sub, hB, sub_self]
  let K : E →L[ℝ] D.ker := A.codRestrict D.ker hA
  let L : E ≃L[ℝ] F × D.ker :=
    { __ := (D.prod K).toLinearMap
      invFun := fun z => B z.1 + z.2.val
      left_inv := by
        intro z
        change B (D z) + (z - B (D z)) = z
        abel
      right_inv := by
        rintro ⟨u, z⟩
        have hz : D z.val = 0 := z.property
        have he : D (B u + z.val) = u := by rw [map_add, hB, hz, add_zero]
        apply Prod.ext
        · exact he
        · apply Subtype.ext
          change (B u + z.val) - B (D (B u + z.val)) = z.val
          rw [he]
          abel
      continuous_toFun := (D.prod K).continuous
      continuous_invFun := (B.continuous.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd) }
  let G (z : E) := (f z, K (z - x))
  have hG (z : E) (hz : z ∈ U) : ContDiffAt ℝ ∞ G z :=
    (hf.contDiffAt (hU.mem_nhds hz)).prodMk
      (K.contDiff.contDiffAt.comp z (contDiffAt_id.sub (contDiffAt_const (c := x))))
  have hDer : HasFDerivAt G (L : E →L[ℝ] F × D.ker) x := by
    have hD : HasFDerivAt f D x :=
      ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hK : HasFDerivAt (fun z => K (z - x)) K x := by
      have hTrans := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const x
      have h := K.hasFDerivAt.comp x hTrans
      rwa [ContinuousLinearMap.comp_id] at h
    exact hD.prodMk hK
  obtain ⟨e₀, he₀, hEq, hE₀, hEi₀⟩ :=
    exists_normed_openLocalDiffeomorph G x L ((hU.eventually_mem hx).mono hG) hDer
  let e := e₀.restrOpen U hU
  have hE : (e : E → F × D.ker) = G := hEq
  refine ⟨e, ⟨he₀, hx⟩, inter_subset_right, ?_, hE₀.mono inter_subset_left,
    hEi₀.mono inter_subset_left, fun z _ => congrArg Prod.fst (congrFun hE z)⟩
  rw [hE]
  simp [G]

end

end Uniruledness.AbelianCover
