import Uniruledness.AbelianCover.BoundaryCollarShrink
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph
import Uniruledness.AbelianCover.LocalDiffeomorphismOpenRange

/-! A smooth product collar along a compact slice survives replacement
of the complement of a retained open neighborhood. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {E F H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {P T : Type*} [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace T] [ChartedSpace K T]

private def nestedOpenImage (U : Opens T) (V : Opens U) : Opens T :=
  ⟨Subtype.val '' (V : Set U), U.isOpenEmbedding'.isOpenMap _ V.isOpen⟩

private def nestedOpenMap (U : Opens T) (V : Opens U) (t : nestedOpenImage U V) : U :=
  ⟨t.val, by obtain ⟨u, _, hu⟩ := t.property; exact hu ▸ u.property⟩

private theorem nestedOpenMap_mem (U : Opens T) (V : Opens U) (t : nestedOpenImage U V) :
    nestedOpenMap U V t ∈ V := by
  obtain ⟨u, hu, he⟩ := t.property
  exact (Subtype.ext he : u = nestedOpenMap U V t) ▸ hu

private def productOpenStrip (U : Opens T) (V : Opens U) : Opens (P × U) :=
  ⟨Prod.snd ⁻¹' (V : Set U), V.isOpen.preimage continuous_snd⟩

private def productNestedOpenDiffeomorph (U : Opens T) (V : Opens U) :
    (P × nestedOpenImage U V) ≃ₘ^∞⟮I.prod J, I.prod J⟯ productOpenStrip (P := P) U V := by
  have hTo : ContMDiff J J ∞ (nestedOpenMap U V) :=
    (ContMDiff.subtypeVal_comp_iff U _).mp contMDiff_subtype_val
  let A := productOpenStrip (P := P) U V
  let S := nestedOpenImage U V
  let f (p : P × S) : A := ⟨(p.1, nestedOpenMap U V p.2), nestedOpenMap_mem U V p.2⟩
  let g (p : A) : P × S := (p.val.1, ⟨p.val.2.val, ⟨p.val.2, p.property, rfl⟩⟩)
  refine { toFun := f, invFun := g, left_inv := fun _ => rfl, right_inv := fun _ => rfl
           contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · exact (ContMDiff.subtypeVal_comp_iff A _).mp (contMDiff_fst.prodMk (hTo.comp contMDiff_snd))
  · apply (contMDiff_fst.comp (contMDiff_subtype_val (U := A))).prodMk
    apply (ContMDiff.subtypeVal_comp_iff S _).mp
    exact (contMDiff_subtype_val (U := U)).comp (contMDiff_snd.comp (contMDiff_subtype_val (U := A)))

variable {D D' L L' M N : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace L]
  [NormedAddCommGroup D'] [NormedSpace ℝ D'] [TopologicalSpace L']
  [TopologicalSpace M] [ChartedSpace L M] [TopologicalSpace N] [ChartedSpace L' N]
  {J₁ : ModelWithCorners ℝ D L} {J₂ : ModelWithCorners ℝ D' L'}

/-- Restrict a smooth compact product collar to a retained open set
and transport it by an injective local diffeomorphism. -/
theorem exists_transferred_smooth_product_collar [CompactSpace P]
    (A O : Opens M) (U : Opens T) (t₀ : U)
    (d : (P × U) ≃ₘ^∞⟮I.prod J, J₁⟯ A)
    (h₀ : ∀ p, (d (p, t₀)).val ∈ O)
    (j : O → N) (hj : IsLocalDiffeomorph J₁ J₂ ∞ j) (hInj : Injective j) :
    ∃ (V : Opens T) (hVU : V ≤ U), t₀.val ∈ V ∧
      ∃ (hRetain : ∀ (p : P) (t : V), (d (p, ⟨t.val, hVU t.property⟩)).val ∈ O)
        (A' : Opens N) (d' : (P × V) ≃ₘ^∞⟮I.prod J, J₂⟯ A'),
      ∀ (p : P) (t : V), (d' (p, t)).val = j ⟨(d (p, ⟨t.val, hVU t.property⟩)).val, hRetain p t⟩ := by
  let S := (Subtype.val ∘ d) ⁻¹' (O : Set M)
  have hS : IsOpen S := O.isOpen.preimage (continuous_subtype_val.comp d.continuous)
  obtain ⟨V₀, ht, hV₀⟩ := exists_product_open_slice_subset t₀ hS h₀
  let V := nestedOpenImage U V₀
  have hVU : V ≤ U := fun _ ⟨u, _, hu⟩ => hu ▸ u.property
  have htV : t₀.val ∈ V := ⟨t₀, ht, rfl⟩
  let R := productOpenStrip (P := P) U V₀
  let D₀ := productNestedOpenDiffeomorph (I := I) (J := J) U V₀ (P := P)
  let m : P × V → M := (Subtype.val ∘ d) ∘ (Subtype.val ∘ D₀)
  have hRetain (x : P × V) : m x ∈ O :=
    hV₀ ⟨mem_univ _, nestedOpenMap_mem U V₀ x.2⟩
  have hm : IsLocalDiffeomorph (I.prod J) J₁ ∞ m := fun x =>
    IsLocalDiffeomorphAt.comp J₁ M (isLocalDiffeomorph_inclusion_comp_diffeomorph R D₀ x)
      (isLocalDiffeomorph_inclusion_comp_diffeomorph A d (D₀ x).val)
  let f (x : P × V) : N := j ⟨m x, hRetain x⟩
  have hf : IsLocalDiffeomorph (I.prod J) J₂ ∞ f := fun x =>
    IsLocalDiffeomorphAt.comp J₂ N (isLocalDiffeomorph_to_opens hm O hRetain x) (hj ⟨m x, hRetain x⟩)
  have hmInj : Injective m := (Subtype.val_injective.comp d.injective).comp
    (Subtype.val_injective.comp D₀.injective)
  have hfInj : Injective f := hInj.comp (fun _ _ h => hmInj (congrArg (fun u : O => u.val) h))
  exact ⟨V, hVU, htV, fun p t => hRetain (p, t), hf.image, IsLocalDiffeomorph.diffeomorphToOpenRange hf hfInj, fun _ _ => rfl⟩

end

end Uniruledness.AbelianCover
