import Uniruledness.AbelianCover.MorseTaylorMatrix
import Mathlib.Topology.Instances.Matrix

/-! For a smooth parameter family, having no degenerate critical
points on a fixed compact chart subset is open in the parameter. -/

namespace Uniruledness.AbelianCover

open Filter Function Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {n : ℕ}

private abbrev V (n : ℕ) := Fin n → ℝ

/-- The derivative and the Hessian determinant in the second
variable vary continuously on an open product where the
parameter family is twice continuously differentiable. -/
theorem continuousOn_parameterized_morseHessian_det
    {F : P → V n → ℝ} {U : Set P} {W : Set (V n)} (hW : IsOpen W)
    (hF : ContDiffOn ℝ 2 (uncurry F) (U ×ˢ W)) :
    ContinuousOn (fun z : P × V n => (morseHessianMatrix (F z.1) z.2).det) (U ×ˢ W) := by
  have hFirst : ContDiffOn ℝ 1 (uncurry (fun a => fderiv ℝ (F a))) (U ×ˢ W) :=
    hF.fderiv_right hW
  have hSecond := hFirst.fderiv_right (n := 0) hW
  have hMat : ContinuousOn (fun z : P × V n => morseHessianMatrix (F z.1) z.2) (U ×ˢ W) := by
    refine continuousOn_pi.mpr ?_
    intro i
    refine continuousOn_pi.mpr ?_
    intro j
    let A : (V n →L[ℝ] V n →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).comp
        (ContinuousLinearMap.apply ℝ (V n →L[ℝ] ℝ) (Pi.single i 1))
    exact A.continuous.comp_continuousOn hSecond.continuousOn
  exact continuous_id.matrix_det.comp_continuousOn hMat

/-- A compact subset on which all critical points are nondegenerate
retains that property after sufficiently small changes of parameter. -/
theorem eventually_nondegenerate_critical_points_on_compact_chart
    {F : P → V n → ℝ} {U : Set P} {W K : Set (V n)}
    (hU : IsOpen U) (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hF : ContDiffOn ℝ 2 (uncurry F) (U ×ˢ W)) {a : P} (ha : a ∈ U)
    (hMorse : ∀ x ∈ K, fderiv ℝ (F a) x = 0 → IsUnit (morseHessianMatrix (F a) x).det) :
    ∀ᶠ b in 𝓝 a, ∀ x ∈ K, fderiv ℝ (F b) x = 0 → IsUnit (morseHessianMatrix (F b) x).det := by
  let D (z : P × V n) := fderiv ℝ (F z.1) z.2
  let H (z : P × V n) := (morseHessianMatrix (F z.1) z.2).det
  let A := (U ×ˢ W) ∩ D ⁻¹' ({0} : Set (V n →L[ℝ] ℝ))ᶜ
  let B := (U ×ˢ W) ∩ H ⁻¹' ({0} : Set ℝ)ᶜ
  have hD : ContinuousOn D (U ×ˢ W) := (hF.fderiv_right (n := 1) hW).continuousOn
  have hH : ContinuousOn H (U ×ˢ W) := continuousOn_parameterized_morseHessian_det hW hF
  have hA : IsOpen A := hD.isOpen_inter_preimage (hU.prod hW) isOpen_compl_singleton
  have hB : IsOpen B := hH.isOpen_inter_preimage (hU.prod hW) isOpen_compl_singleton
  have hProd : ({a} : Set P) ×ˢ K ⊆ A ∪ B := by
    rintro ⟨b, x⟩ ⟨hb, hx⟩
    have hba : b = a := hb
    subst b
    by_cases hc : fderiv ℝ (F a) x = 0
    · exact Or.inr ⟨⟨ha, hKW hx⟩, (hMorse x hx hc).ne_zero⟩
    · exact Or.inl ⟨⟨ha, hKW hx⟩, hc⟩
  obtain ⟨U', K', hU', _, ha', hK', hSub⟩ := generalized_tube_lemma isCompact_singleton hK (hA.union hB) hProd
  filter_upwards [hU'.mem_nhds (ha' rfl)] with b hb x hx hc
  have hGood := hSub (show (b, x) ∈ U' ×ˢ K' from ⟨hb, hK' hx⟩)
  rcases hGood with h | h
  · exact False.elim (h.2 hc)
  · exact isUnit_iff_ne_zero.mpr (fun hz => h.2 (show H (b, x) ∈ ({0} : Set ℝ) from hz))

end

end Uniruledness.AbelianCover
