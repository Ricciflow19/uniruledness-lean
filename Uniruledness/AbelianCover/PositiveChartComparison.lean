import Uniruledness.AbelianCover.PositiveJacobianAtlas

/-! Positive coordinate comparisons with an oriented atlas
preserve the orientation of transitions between the new charts. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped Topology

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M]

/-- The transition between two smooth local charts has positive
Jacobian if their comparisons with two compatible reference
charts have positive Jacobians at the same point. -/
theorem det_fderiv_chart_transition_pos_of_comparisons
    (c₀ c₁ e₀ e₁ : OpenPartialHomeomorph M E) (x : M)
    (hc₀ : x ∈ c₀.source) (hc₁ : x ∈ c₁.source)
    (he₀ : x ∈ e₀.source)
    (hA : DifferentiableAt ℝ (e₀ ∘ c₀.symm) (c₀ x))
    (hL : DifferentiableAt ℝ (c₀ ∘ e₀.symm) (e₀ x))
    (hB : DifferentiableAt ℝ (c₁ ∘ c₀.symm) (c₀ x))
    (hG : DifferentiableAt ℝ (e₁ ∘ c₁.symm) (c₁ x))
    (hApos : 0 < (fderiv ℝ (e₀ ∘ c₀.symm) (c₀ x)).toLinearMap.det)
    (hBpos : 0 < (fderiv ℝ (c₁ ∘ c₀.symm) (c₀ x)).toLinearMap.det)
    (hGpos : 0 < (fderiv ℝ (e₁ ∘ c₁.symm) (c₁ x)).toLinearMap.det) :
    0 < (fderiv ℝ (e₁ ∘ e₀.symm) (e₀ x)).toLinearMap.det := by
  let A := e₀ ∘ c₀.symm
  let L := c₀ ∘ e₀.symm
  let B := c₁ ∘ c₀.symm
  let G := e₁ ∘ c₁.symm
  let p := e₀ x
  have hLp : L p = c₀ x := by
    change c₀ (e₀.symm (e₀ x)) = _
    rw [e₀.left_inv he₀]
  have hBp : B (L p) = c₁ x := by
    rw [hLp]
    change c₁ (c₀.symm (c₀ x)) = _
    rw [c₀.left_inv hc₀]
  have hMem (c : OpenPartialHomeomorph M E) (hc : x ∈ c.source) :
      p ∈ (e₀.symm.trans c).source := by
    change e₀ x ∈ e₀.target ∧ e₀.symm (e₀ x) ∈ c.source
    exact ⟨e₀.map_source he₀, by rwa [e₀.left_inv he₀]⟩
  have hId : A ∘ L =ᶠ[𝓝 p] id := by
    filter_upwards [(e₀.symm.trans c₀).open_source.eventually_mem (hMem c₀ hc₀)] with z hz
    change e₀ (c₀.symm (c₀ (e₀.symm z))) = z
    have hz' : z ∈ e₀.target ∧ e₀.symm z ∈ c₀.source := hz
    rw [c₀.left_inv hz'.2, e₀.right_inv hz'.1]
  have hAB : HasFDerivAt (A ∘ L)
      ((fderiv ℝ A (c₀ x)).comp (fderiv ℝ L p)) p :=
    (show HasFDerivAt A (fderiv ℝ A (c₀ x)) (L p) by rw [hLp]; exact hA.hasFDerivAt).comp p
      hL.hasFDerivAt
  have hInv := hAB.fderiv
  rw [hId.fderiv_eq, fderiv_id] at hInv
  have hDet := congrArg (fun K : E →L[ℝ] E => K.toLinearMap.det) hInv
  change (LinearMap.id : E →ₗ[ℝ] E).det =
    ((fderiv ℝ A (c₀ x)).toLinearMap.comp (fderiv ℝ L p).toLinearMap).det at hDet
  rw [LinearMap.det_id, LinearMap.det_comp] at hDet
  have hLpos : 0 < (fderiv ℝ L p).toLinearMap.det :=
    pos_of_mul_pos_right (hDet ▸ zero_lt_one) hApos.le
  have hGerm : e₁ ∘ e₀.symm =ᶠ[𝓝 p] G ∘ B ∘ L := by
    filter_upwards [(e₀.symm.trans c₀).open_source.eventually_mem (hMem c₀ hc₀),
      (e₀.symm.trans c₁).open_source.eventually_mem (hMem c₁ hc₁)] with z hz₀ hz₁
    change e₁ (e₀.symm z) = e₁ (c₁.symm (c₁ (c₀.symm (c₀ (e₀.symm z)))))
    have hz₀' : e₀.symm z ∈ c₀.source := hz₀.2
    have hz₁' : e₀.symm z ∈ c₁.source := hz₁.2
    rw [c₀.left_inv hz₀', c₁.left_inv hz₁']
  have hBD : HasFDerivAt (B ∘ L) ((fderiv ℝ B (c₀ x)).comp (fderiv ℝ L p)) p :=
    (show HasFDerivAt B (fderiv ℝ B (c₀ x)) (L p) by rw [hLp]; exact hB.hasFDerivAt).comp p
      hL.hasFDerivAt
  have hGD : HasFDerivAt (G ∘ B ∘ L)
      ((fderiv ℝ G (c₁ x)).comp ((fderiv ℝ B (c₀ x)).comp (fderiv ℝ L p))) p :=
    (show HasFDerivAt G (fderiv ℝ G (c₁ x)) ((B ∘ L) p) by
      change HasFDerivAt G _ (B (L p))
      rw [hBp]
      exact hG.hasFDerivAt).comp p hBD
  change 0 < (fderiv ℝ (e₁ ∘ e₀.symm) p).toLinearMap.det
  rw [hGerm.fderiv_eq, hGD.fderiv]
  change 0 < ((fderiv ℝ G (c₁ x)).toLinearMap.comp
    ((fderiv ℝ B (c₀ x)).toLinearMap.comp (fderiv ℝ L p).toLinearMap)).det
  rw [LinearMap.det_comp, LinearMap.det_comp]
  exact mul_pos hGpos (mul_pos hBpos hLpos)

end

end Uniruledness.AbelianCover
