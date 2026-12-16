import Uniruledness.AbelianCover.RegularBandFlow
import Uniruledness.AbelianCover.RegularLevelManifold

/-! A compact regular band is smoothly a product of any one of
its regular levels with the original height interval. -/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I] [TopologicalSpace M] [T2Space M]
  [SigmaCompactSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

/-- The open region between two specified heights. -/
def regularHeightBand {M : Type} [TopologicalSpace M]
    (f : M → ℝ) (hf : Continuous f) (l u : ℝ) : Opens M :=
  ⟨f ⁻¹' Ioo l u, isOpen_Ioo.preimage hf⟩

set_option maxHeartbeats 11000000 in
/-- The unit-height flow trivializes a compact regular band, fixes
the reference level and reads height as the product coordinate. -/
theorem exists_compactRegularBand_productDiffeomorph
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    {l a u : ℝ} (ha : a ∈ Ioo l u) {d : ℕ}
    (A : RegularLevelAtlas (I := I) f a d)
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → mfderiv (J (I → ℝ)) R f x ≠ 0) :
    letI := A.chartedSpace
    let T : Opens ℝ := ⟨Ioo l u, isOpen_Ioo⟩
    ∃ D : ({x // f x = a} × T) ≃ₘ^∞⟮(J (Fin d → ℝ)).prod R, J (I → ℝ)⟯
        regularHeightBand f hf.continuous l u,
      (∀ x, f (D x).val = x.2.val) ∧ ∀ x : {x // f x = a}, (D (x, ⟨a, ha⟩)).val = x.val := by
  let := A.chartedSpace
  let := A.isManifold
  let T : Opens ℝ := ⟨Ioo l u, isOpen_Ioo⟩
  let U := regularHeightBand f hf.continuous l u
  let X := {x // f x = a}
  let K := (J (Fin d → ℝ)).prod R
  obtain ⟨C, W, hC, hOff, hSmooth, hUnit, _⟩ :=
    exists_compactlySupported_unitHeightVectorField_matching f hf (K := f ⁻¹' Icc l u)
      (A := ∅) (U := ∅) hK isClosed_empty (empty_subset _) isOpen_empty (empty_subset _)
      hRegular (fun _ => 0) contMDiffOn_empty (by simp)
  obtain ⟨Φ, hΦ, hZero, hFlow, hAdd⟩ := exists_smooth_manifoldFlow_of_compact_support W hSmooth hC hOff
  have hW (p : M) (hp : f p ∈ Ioo l u) : mfderiv (J (I → ℝ)) R f p (W p) = (1 : ℝ) :=
    hUnit p (Ioo_subset_Icc_self hp)
  have hFlowHeight (x : M) {s t : ℝ} (hs : s ∈ Ioo l u) (ht : t ∈ Ioo l u) (hx : f x = s) :
      f (Φ (x, t - s)) = t := regularBandFlow_height_eq f hf W Φ hΦ hZero hFlow hW x hs ht hx
  let F₀ (p : X × T) := Φ (p.1.val, p.2.val - a)
  have hHeight (p : X × T) : f (F₀ p) = p.2.val :=
    hFlowHeight p.1.val ha p.2.property p.1.property
  let G₀ (x : U) := Φ (x.val, a - f x.val)
  have hBack (x : U) : f (G₀ x) = a := hFlowHeight x.val x.property ha rfl
  let S (p : X × T) : U := ⟨F₀ p,
    show f (F₀ p) ∈ Ioo l u from (hHeight p).symm ▸ p.2.property⟩
  let V (x : U) : X × T := (⟨G₀ x, hBack x⟩, ⟨f x.val, x.property⟩)
  have hLeft (p : X × T) : V (S p) = p := by
    apply Prod.ext
    · apply Subtype.ext
      change Φ (Φ (p.1.val, p.2.val - a), a - f (F₀ p)) = p.1.val
      rw [hHeight, ← hAdd, show p.2.val - a + (a - p.2.val) = 0 by ring, hZero]
    · exact Subtype.ext (hHeight p)
  have hRight (x : U) : S (V x) = x := by
    apply Subtype.ext
    change Φ (Φ (x.val, a - f x.val), f x.val - a) = x.val
    rw [← hAdd, show a - f x.val + (f x.val - a) = 0 by ring, hZero]
  have hS : ContMDiff K (J (I → ℝ)) ∞ S := by
    apply (ContMDiff.subtypeVal_comp_iff U S).mp
    have h₁ : ContMDiff K (J (I → ℝ)) ∞ (fun p : X × T => p.1.val) :=
      A.contMDiff_subtype_val.comp contMDiff_fst
    have h₂ : ContMDiff K R ∞ (fun p : X × T => p.2.val - a) :=
      ((contMDiff_subtype_val (U := T)).comp contMDiff_snd).sub contMDiff_const
    exact hΦ.comp (h₁.prodMk h₂)
  have hV : ContMDiff (J (I → ℝ)) K ∞ V := by
    have hHeight' : ContMDiff (J (I → ℝ)) R ∞ (fun x : U => f x.val) := hf.comp contMDiff_subtype_val
    have hG₀ : ContMDiff (J (I → ℝ)) (J (I → ℝ)) ∞ G₀ :=
      hΦ.comp (contMDiff_subtype_val.prodMk (contMDiff_const.sub hHeight'))
    exact ((A.contMDiff_into_iff (J (I → ℝ)) _).mpr hG₀).prodMk
      ((ContMDiff.subtypeVal_comp_iff T _).mp hHeight')
  let D : (X × T) ≃ₘ^∞⟮K, J (I → ℝ)⟯ U :=
    { toFun := S, invFun := V, left_inv := hLeft, right_inv := hRight,
      contMDiff_toFun := hS, contMDiff_invFun := hV }
  refine ⟨D, hHeight, ?_⟩
  intro x
  change Φ (x.val, a - a) = x.val
  rw [sub_self, hZero]

end

end Uniruledness.AbelianCover
