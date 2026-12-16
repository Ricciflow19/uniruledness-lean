import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph

/-! Restrict the time factor of a smooth product collar, retaining
its parametrization on the smaller open region. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {E F G H K L P Y M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace L]
  [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace Y] [ChartedSpace K Y]
  [TopologicalSpace M] [ChartedSpace L M]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {K' : ModelWithCorners ℝ G L}
  {V : Opens Y} {U : Opens M}

/-- The image of the product collar over a smaller open interval. -/
def restrictedSmoothProductCollarRegion
    (D : (P × V) ≃ₘ^∞⟮I.prod J, K'⟯ U) (T : Opens Y) : Opens M :=
  ⟨Subtype.val '' (D '' {p : P × V | p.2.val ∈ T}),
    U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
      (D.toHomeomorph.isOpenMap _ (T.isOpen.preimage (continuous_subtype_val.comp continuous_snd)))⟩

/-- Restricting the time variable retains the product
diffeomorphism on its open image. -/
def restrictSmoothProductCollar
    (D : (P × V) ≃ₘ^∞⟮I.prod J, K'⟯ U) (T : Opens Y) (hTV : T ≤ V) :
    (P × T) ≃ₘ^∞⟮I.prod J, K'⟯ restrictedSmoothProductCollarRegion D T := by
  let W := restrictedSmoothProductCollarRegion D T
  have hWU : W ≤ U := by rintro _ ⟨x, _, rfl⟩; exact x.property
  let i : T → V := Opens.inclusion hTV
  let j : W → U := Opens.inclusion hWU
  let F (p : P × T) := D (p.1, i p.2)
  have hF (p : P × T) : (F p).val ∈ W :=
    ⟨F p, ⟨(p.1, i p.2), p.2.property, rfl⟩, rfl⟩
  have hBack (x : W) : (D.symm (j x)).2.val ∈ T := by
    obtain ⟨y, ⟨z, hz, he⟩, hy⟩ := x.property
    have hy' : y = j x := Subtype.ext hy
    have hq : D.symm (j x) = z := by rw [← hy', ← he, D.symm_apply_apply]
    exact hq.symm ▸ hz
  let B (x : W) : P × T := ((D.symm (j x)).1, ⟨(D.symm (j x)).2.val, hBack x⟩)
  refine
    { toFun := fun p => ⟨(F p).val, hF p⟩
      invFun := B
      left_inv := ?_
      right_inv := ?_
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · intro p
    have he : D.symm (j ⟨(F p).val, hF p⟩) = (p.1, i p.2) := D.symm_apply_apply _
    exact Prod.ext (congrArg (fun q : P × V => q.1) he)
      (Subtype.ext (congrArg (fun q : P × V => q.2.val) he))
  · intro x
    apply Subtype.ext
    have he : ((B x).1, i (B x).2) = D.symm (j x) := Prod.ext rfl (Subtype.ext rfl)
    exact congrArg (fun y : U => y.val) ((congrArg D he).trans (D.apply_symm_apply (j x)))
  · have hSmooth : ContMDiff (I.prod J) K' ∞ F :=
      D.contMDiff.comp (contMDiff_fst.prodMk ((contMDiff_inclusion hTV).comp contMDiff_snd))
    exact (ContMDiff.subtypeVal_comp_iff W _).mp ((contMDiff_subtype_val (U := U)).comp hSmooth)
  · have hSmooth : ContMDiff K' (I.prod J) ∞ (D.symm ∘ j) := D.symm.contMDiff.comp (contMDiff_inclusion hWU)
    have hRightV : ContMDiff K' J ∞ (fun x : W => (D.symm (j x)).2) := contMDiff_snd.comp hSmooth
    have hRight : ContMDiff K' J ∞ (fun x : W => (B x).2) :=
      (ContMDiff.subtypeVal_comp_iff T _).mp ((contMDiff_subtype_val (U := V)).comp hRightV)
    exact (contMDiff_fst.comp hSmooth).prodMk hRight

@[simp]
theorem restrictSmoothProductCollar_val
    (D : (P × V) ≃ₘ^∞⟮I.prod J, K'⟯ U) (T : Opens Y) (hTV : T ≤ V) (p : P × T) :
    (restrictSmoothProductCollar D T hTV p).val = (D (p.1, Opens.inclusion hTV p.2)).val := rfl

end

end Uniruledness.AbelianCover
