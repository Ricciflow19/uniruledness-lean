import Uniruledness.AbelianCover.RegularBandLevelTransport
import Uniruledness.AbelianCover.MorseRegularityParameterStability

/-! Compactness of the closed regular band itself suffices to
identify its exact boundary levels. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev R := J ℝ

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace E M] [IsManifold (J E) ∞ M]

set_option maxHeartbeats 6200000 in
/-- The endpoints of a compact closed regular band are carried
onto one another by an ambient smooth diffeomorphism. -/
theorem exists_closedRegularBand_ambientDiffeomorph
    (f : M → ℝ) (hf : ContMDiff (J E) R ∞ f)
    {l u a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u)
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → mfderiv (J E) R f x ≠ 0) :
    ∃ D : M ≃ₘ^∞⟮J E, J E⟯ M, ∀ x, f x = a ↔ f (D x) = b := by
  let U := {x : M | mfderiv (J E) R f x ≠ 0}
  have hFam : ContMDiff (R.prod (J E)) R ∞ (uncurry (fun _ : ℝ => f)) := hf.comp contMDiff_snd
  have hU : IsOpen U := (isOpen_parameterized_mfderiv_ne_zero hFam).preimage
    (continuous_const.prodMk continuous_id : Continuous (fun x : M => ((0 : ℝ), x)))
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨O, hO, hKO, hOU, hOC⟩ := exists_open_between_and_isCompact_closure hK hU hRegular
  obtain ⟨C, W, hC, hOff, hW, hUnit, _⟩ :=
    exists_compactlySupported_unitHeightVectorField_matching f hf (K := closure O)
      (A := ∅) (U := ∅) hOC isClosed_empty (empty_subset _) isOpen_empty (empty_subset _)
      (fun x hx => hOU hx) (fun _ => 0) contMDiffOn_empty (by simp)
  obtain ⟨Φ, hΦ, hZero, hFlow, hAdd⟩ := exists_smooth_manifoldFlow_of_compact_support W hW hC hOff
  have hHit (x : M) {c d : ℝ} (hc : c ∈ Icc l u) (hd : d ∈ Icc l u) (hx : f x = c) :
      f (Φ (x, d - c)) = d := by
    let g (t : ℝ) := f (Φ (x, t))
    have hΦx : Continuous (fun t => Φ (x, t)) := hΦ.continuous.comp (continuous_const.prodMk continuous_id)
    have hg : Continuous g := hf.continuous.comp hΦx
    have hG₀ : g 0 = c := (congrArg f (hZero x)).trans hx
    have hLocal (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) (d - c)) (he : g t = g 0 + (t - 0)) :
        ∀ᶠ s in 𝓝 t, HasDerivAt g 1 s := by
      have htK : Φ (x, t) ∈ f ⁻¹' Icc l u := by
        change g t ∈ Icc l u
        rw [he, hG₀, sub_zero]
        rcases le_total c d with hcd | hdc
        · rw [uIcc_of_le (sub_nonneg.mpr hcd)] at ht
          exact ⟨by linarith [hc.1, ht.1], by linarith [hd.2, ht.2]⟩
        · rw [uIcc_of_ge (sub_nonpos.mpr hdc)] at ht
          exact ⟨by linarith [hd.1, ht.1], by linarith [hc.2, ht.2]⟩
      filter_upwards [hΦx.continuousAt.eventually (hO.eventually_mem (hKO htK))] with s hs
      exact (hUnit _ (subset_closure hs)) ▸
        hasDerivAt_height_along_integralCurve f (hf.mdifferentiable (by simp)) W (hFlow x) s
    have hValue := eqOn_affine_of_locally_unit_derivative_at_coincidence g hg left_mem_uIcc
      hLocal _ right_mem_uIcc
    change g (d - c) = d
    rw [hValue, hG₀]
    ring
  let D : M ≃ₘ^∞⟮J E, J E⟯ M := {
    toFun := fun x => Φ (x, b - a)
    invFun := fun y => Φ (y, a - b)
    left_inv := fun x => by
      change Φ (Φ (x, b - a), a - b) = x
      rw [← hAdd, show b - a + (a - b) = 0 by ring, hZero]
    right_inv := fun y => by
      change Φ (Φ (y, a - b), b - a) = y
      rw [← hAdd, show a - b + (b - a) = 0 by ring, hZero]
    contMDiff_toFun := hΦ.comp (contMDiff_id.prodMk contMDiff_const)
    contMDiff_invFun := hΦ.comp (contMDiff_id.prodMk contMDiff_const) }
  refine ⟨D, fun x => ⟨hHit x ha hb, ?_⟩⟩
  intro hx
  have h := hHit (D x) hb ha hx
  change f (D.symm (D x)) = a at h
  rwa [D.symm_apply_apply] at h

end

end Uniruledness.AbelianCover
