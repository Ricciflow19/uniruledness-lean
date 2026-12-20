import Uniruledness.AbelianCover.PartialDiffeomorphismOfRegularLevels

/-! Transverse intersections are preserved under a diffeomorphism
between different linearly equivalent real coordinate models. -/

namespace Uniruledness.AbelianCover

open Function Set
open scoped ContDiff Manifold

noncomputable section

private abbrev Model (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)

variable {D D' F F' P Q M N : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup D'] [NormedSpace ℝ D']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [TopologicalSpace P] [ChartedSpace D P]
  [TopologicalSpace Q] [ChartedSpace D' Q]
  [TopologicalSpace M] [ChartedSpace F M]
  [TopologicalSpace N] [ChartedSpace F' N]

set_option maxHeartbeats 6000000 in
/-- Postcomposition by a diffeomorphism and a change of linear
coordinate model preserve transverse intersections. -/
theorem IsTransverseIntersectionAt.comp_diffeomorph_linear_model
    {e : P → M} {j : Q → M} {x : P} {y : Q}
    (h : IsTransverseIntersectionAt (D := D) (D' := D') (F := F) e j x y)
    (J : M ≃ₘ^∞⟮Model F, Model F'⟯ N) (L : F ≃L[ℝ] F') :
    IsTransverseIntersectionAt (D := D) (D' := D') (F := F') (J ∘ e) (J ∘ j) x y := by
  obtain ⟨c₁, c₂, c, hx, hy, hex, hjy, hc₁, hc₂, hc, hci, hD⟩ := h
  let J' := J.symm.toHomeomorph.toOpenPartialHomeomorph
  let A := J'.trans c
  let B := L.toHomeomorph.toOpenPartialHomeomorph
  let c' := A.trans B
  have hAC (z : N) : z ∈ c'.source ↔ z ∈ A.source := by
    change (z ∈ A.source ∧ A z ∈ (univ : Set F)) ↔ z ∈ A.source
    simp
  have hxC : J (e x) ∈ c'.source := (hAC _).mpr ⟨mem_univ _, by
    change J.symm (J (e x)) ∈ c.source
    simpa only [J.symm_apply_apply] using hex⟩
  have hyC : J (j y) ∈ c'.source := (hAC _).mpr ⟨mem_univ _, by
    change J.symm (J (j y)) ∈ c.source
    simpa only [J.symm_apply_apply] using hjy⟩
  have hA : ContMDiffOn (Model F') (Model F) ∞ A A.source :=
    hc.comp J.symm.contMDiff.contMDiffOn (fun _ hz => hz.2)
  have hAi : ContMDiffOn (Model F) (Model F') ∞ A.symm A.target :=
    J.contMDiff.comp_contMDiffOn (hci.mono inter_subset_left)
  have hC : ContMDiffOn (Model F') (Model F') ∞ c' c'.source :=
    L.contDiff.contMDiff.comp_contMDiffOn (hA.mono inter_subset_left)
  have hCi : ContMDiffOn (Model F') (Model F') ∞ c'.symm c'.target :=
    hAi.comp L.symm.contDiff.contMDiff.contMDiffOn (fun _ hz => hz.2)
  let f := intersectionEquationInCharts e j c₁ c₂ c
  let z₀ := (c₁ x, c₂ y)
  have he : intersectionEquationInCharts (J ∘ e) (J ∘ j) c₁ c₂ c' = L ∘ f := by
    funext z
    change L (c (J.symm (J (e (c₁.symm z.1))))) - L (c (J.symm (J (j (c₂.symm z.2))))) =
      L (c (e (c₁.symm z.1)) - c (j (c₂.symm z.2)))
    rw [J.symm_apply_apply, J.symm_apply_apply, map_sub]
  have hf : DifferentiableAt ℝ f z₀ := by
    by_contra hn
    have hz : fderiv ℝ f z₀ = 0 := fderiv_zero_of_not_differentiableAt hn
    have hSurj : Surjective (fderiv ℝ f z₀) := hD
    rw [hz] at hSurj
    obtain ⟨a, ha⟩ := exists_ne (0 : F)
    obtain ⟨q, hq⟩ := hSurj a
    exact ha hq.symm
  refine ⟨c₁, c₂, c', hx, hy, hxC, hyC, hc₁, hc₂, hC, hCi, ?_⟩
  rw [he]
  have hDer := (L.hasFDerivAt.comp z₀ hf.hasFDerivAt).fderiv
  change Surjective (fderiv ℝ (L ∘ f) z₀)
  rw [hDer]
  exact L.surjective.comp hD

end

end Uniruledness.AbelianCover
