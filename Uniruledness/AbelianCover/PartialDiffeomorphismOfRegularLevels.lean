import Uniruledness.AbelianCover.RegularLevelManifold
import Uniruledness.AbelianCover.FiniteTransverseIntersections

/-! Smooth identifications between regular levels of
different heights preserve transverse intersections. -/

namespace Uniruledness.AbelianCover

open Function Set
open scoped ContDiff Manifold

noncomputable section

private abbrev Model (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)

section Levels

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {f g : M → ℝ} {b c : ℝ} {d : ℕ}

/-- An ambient partial diffeomorphism identifying two
complete regular levels restricts to a diffeomorphism in
their respective smooth level atlases. -/
def RegularLevelAtlas.restrictPartialDiffeomorph
    (A : RegularLevelAtlas (I := I) f b d) (B : RegularLevelAtlas (I := I) g c d)
    (S : OpenPartialHomeomorph M M)
    (hSrc : f ⁻¹' {b} ⊆ S.source) (hTgt : g ⁻¹' {c} ⊆ S.target)
    (hS : ContMDiffOn (Model (I → ℝ)) (Model (I → ℝ)) ∞ S S.source)
    (hSi : ContMDiffOn (Model (I → ℝ)) (Model (I → ℝ)) ∞ S.symm S.target)
    (hHeight : ∀ y ∈ S.source, f y = b ↔ g (S y) = c) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    {x // f x = b} ≃ₘ^∞⟮Model (Fin d → ℝ), Model (Fin d → ℝ)⟯ {x // g x = c} := by
  letI := A.chartedSpace
  letI := B.chartedSpace
  let u (x : {x // f x = b}) : {x // g x = c} := ⟨S x.1, (hHeight _ (hSrc x.2)).mp x.2⟩
  let v (y : {x // g x = c}) : {x // f x = b} := ⟨S.symm y.1,
    (hHeight _ (S.map_target (hTgt y.2))).mpr ((congrArg g (S.right_inv (hTgt y.2))).trans y.2)⟩
  refine
    { toFun := u
      invFun := v
      left_inv := fun x => Subtype.ext (S.left_inv (hSrc x.2))
      right_inv := fun y => Subtype.ext (S.right_inv (hTgt y.2))
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · exact (B.contMDiff_into_iff (Model (Fin d → ℝ)) u).mpr
      (hS.comp_contMDiff A.contMDiff_subtype_val (fun x => hSrc x.2))
  · exact (A.contMDiff_into_iff (Model (Fin d → ℝ)) v).mpr
      (hSi.comp_contMDiff B.contMDiff_subtype_val (fun y => hTgt y.2))

end Levels

section Transversality

variable {D D' F P Q M N : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup D'] [NormedSpace ℝ D']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace D P]
  [TopologicalSpace Q] [ChartedSpace D' Q]
  [TopologicalSpace M] [ChartedSpace F M] [TopologicalSpace N] [ChartedSpace F N]

/-- Postcomposition by a smooth diffeomorphism preserves
transversality. Its inverse changes the common target chart
and leaves the coordinate difference equation identical. -/
theorem IsTransverseIntersectionAt.comp_diffeomorph {e : P → M} {j : Q → M} {x : P} {y : Q}
    (h : IsTransverseIntersectionAt (D := D) (D' := D') (F := F) e j x y)
    (J : M ≃ₘ^∞⟮Model F, Model F⟯ N) :
    IsTransverseIntersectionAt (D := D) (D' := D') (F := F) (J ∘ e) (J ∘ j) x y := by
  obtain ⟨c₁, c₂, c, hx, hy, hex, hjy, hc₁, hc₂, hc, hci, hD⟩ := h
  let J' := J.symm.toHomeomorph.toOpenPartialHomeomorph
  let c' := J'.trans c
  have hxC : J (e x) ∈ c'.source := by
    refine ⟨mem_univ _, ?_⟩
    change J.symm (J (e x)) ∈ c.source
    simpa only [J.symm_apply_apply] using hex
  have hyC : J (j y) ∈ c'.source := by
    refine ⟨mem_univ _, ?_⟩
    change J.symm (J (j y)) ∈ c.source
    simpa only [J.symm_apply_apply] using hjy
  have hC : ContMDiffOn (Model F) (Model F) ∞ c' c'.source :=
    hc.comp J.symm.contMDiff.contMDiffOn (fun _ hz => hz.2)
  have hCi : ContMDiffOn (Model F) (Model F) ∞ c'.symm c'.target :=
    J.contMDiff.comp_contMDiffOn (hci.mono inter_subset_left)
  have he : intersectionEquationInCharts (J ∘ e) (J ∘ j) c₁ c₂ c' =
      intersectionEquationInCharts e j c₁ c₂ c := by
    funext z
    change c (J.symm (J (e (c₁.symm z.1)))) - c (J.symm (J (j (c₂.symm z.2)))) = _
    simp only [J.symm_apply_apply, intersectionEquationInCharts]
  exact ⟨c₁, c₂, c', hx, hy, hxC, hyC, hc₁, hc₂, hC, hCi, he.symm ▸ hD⟩

end Transversality

end

end Uniruledness.AbelianCover
