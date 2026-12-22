import Uniruledness.AbelianCover.RegularLevelManifold

/-! Smooth maps through open subsets of regular levels. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type*} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {f : M → ℝ} {a b : ℝ} {d : ℕ}

private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)

set_option maxHeartbeats 2600000 in
/-- On an open domain, smoothness into a regular level can be checked
after including into the ambient manifold. -/
theorem RegularLevelAtlas.contMDiffOn_into_iff (A : RegularLevelAtlas (I := I) f a d)
    {F H P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace P] [ChartedSpace H P] (J : ModelWithCorners ℝ F H)
    (g : P → {x // f x = a}) {U : Set P} (hU : IsOpen U) :
    letI := A.chartedSpace
    ContMDiffOn J (Model (Fin d)) ∞ g U ↔ ContMDiffOn J (Model I) ∞ (Subtype.val ∘ g) U := by
  let := A.chartedSpace
  let S : Opens P := ⟨U, hU⟩
  refine ⟨fun h => A.contMDiff_subtype_val.comp_contMDiffOn h, fun h => ?_⟩
  have hLift : ContMDiff J (Model I) ∞ (fun x : S => (g x.1).1) := by
    intro x
    exact (contMDiffAt_subtype_iff (U := S)).mpr ((h x.1 x.2).contMDiffAt (hU.mem_nhds x.2))
  have hGs := (A.contMDiff_into_iff J (fun x : S => g x.1)).mpr hLift
  intro x hx
  exact ((contMDiffAt_subtype_iff (U := S) (x := ⟨x, hx⟩)).mp (hGs ⟨x, hx⟩)).contMDiffWithinAt

set_option maxHeartbeats 3000000 in
/-- An ambient diffeomorphism identifying two open parts of regular
levels restricts to a diffeomorphism of those parts. -/
def RegularLevelAtlas.restrictOpenDiffeomorph
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) f b d)
    (U : Opens {x // f x = a}) (V : Opens {x // f x = b})
    (D : M ≃ₘ^∞⟮Model I, Model I⟯ M)
    (hU : ∀ x : U, ∃ y : V, y.1.1 = D x.1.1)
    (hV : ∀ y : V, ∃ x : U, y.1.1 = D x.1.1) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    U ≃ₘ^∞⟮Model (Fin d), Model (Fin d)⟯ V := by
  classical
  letI := A.chartedSpace
  letI := B.chartedSpace
  let g (x : U) := Classical.choose (hU x)
  let k (y : V) := Classical.choose (hV y)
  have hg (x : U) : (g x).1.1 = D x.1.1 := Classical.choose_spec (hU x)
  have hk (y : V) : (k y).1.1 = D.symm y.1.1 := by
    exact ((congrArg D.symm (Classical.choose_spec (hV y))).trans (D.left_inv _)).symm
  refine
    { toFun := g, invFun := k
      left_inv := fun x => Subtype.ext (Subtype.ext (by rw [hk, hg]; exact D.left_inv _))
      right_inv := fun y => Subtype.ext (Subtype.ext (by rw [hg, hk]; exact D.right_inv _))
      contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · apply (ContMDiff.subtypeVal_comp_iff V g).mp
    apply (B.contMDiff_into_iff (Model (Fin d)) (Subtype.val ∘ g)).mpr
    exact (D.contMDiff.comp (A.contMDiff_subtype_val.comp (_root_.contMDiff_subtype_val (U := U)))).congr hg
  · apply (ContMDiff.subtypeVal_comp_iff U k).mp
    apply (A.contMDiff_into_iff (Model (Fin d)) (Subtype.val ∘ k)).mpr
    exact (D.symm.contMDiff.comp (B.contMDiff_subtype_val.comp (_root_.contMDiff_subtype_val (U := V)))).congr hk

/-- The open-level restriction acts by the original ambient map. -/
theorem RegularLevelAtlas.restrictOpenDiffeomorph_apply
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) f b d)
    (U : Opens {x // f x = a}) (V : Opens {x // f x = b})
    (D : M ≃ₘ^∞⟮Model I, Model I⟯ M)
    (hU : ∀ x : U, ∃ y : V, y.1.1 = D x.1.1)
    (hV : ∀ y : V, ∃ x : U, y.1.1 = D x.1.1) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    ∀ x : U, (A.restrictOpenDiffeomorph B U V D hU hV x).1.1 = D x.1.1 :=
  fun x => Classical.choose_spec (hU x)

/-- Restricting the ambient manifold to an open submanifold
restricts the regular level to the corresponding open part. -/
def RegularLevelAtlas.openAmbientDiffeomorph
    (A : RegularLevelAtlas (I := I) f a d) (O : Opens M)
    (B : RegularLevelAtlas (I := I) (f ∘ (Subtype.val : O → M)) a d) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    let U : Opens {x : M // f x = a} := ⟨Subtype.val ⁻¹' O, O.isOpen.preimage continuous_subtype_val⟩
    {x : O // (f ∘ (Subtype.val : O → M)) x = a} ≃ₘ^∞⟮Model (Fin d), Model (Fin d)⟯ U := by
  letI := A.chartedSpace
  letI := B.chartedSpace
  let U : Opens {x : M // f x = a} := ⟨Subtype.val ⁻¹' O, O.isOpen.preimage continuous_subtype_val⟩
  let p (x : {x : O // (f ∘ (Subtype.val : O → M)) x = a}) : U := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
  let q (y : U) : {x : O // (f ∘ (Subtype.val : O → M)) x = a} := ⟨⟨y.val.val, y.property⟩, y.val.property⟩
  refine
    { toFun := p
      invFun := q
      left_inv := fun x => Subtype.ext (Subtype.ext rfl)
      right_inv := fun y => Subtype.ext (Subtype.ext rfl)
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · apply (ContMDiff.subtypeVal_comp_iff U p).mp
    apply (A.contMDiff_into_iff (Model (Fin d)) (Subtype.val ∘ p)).mpr
    exact (_root_.contMDiff_subtype_val (U := O)).comp B.contMDiff_subtype_val
  · apply (B.contMDiff_into_iff (Model (Fin d)) q).mpr
    apply (ContMDiff.subtypeVal_comp_iff O (Subtype.val ∘ q)).mp
    exact A.contMDiff_subtype_val.comp (_root_.contMDiff_subtype_val (U := U))

end

end Uniruledness.AbelianCover
