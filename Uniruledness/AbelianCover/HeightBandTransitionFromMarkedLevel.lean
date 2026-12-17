import Uniruledness.AbelianCover.CompactRegularBandProduct
import Uniruledness.AbelianCover.SmoothOpenSubsetTransition

/-! A diffeomorphism of marked regular levels extends over a
common height band and provides a smooth overlap for the traces. -/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

/-- Reading the same open region inside a larger open subset
preserves its smooth structure. -/
def diffeomorphToNestedOpen {H E M : Type} [TopologicalSpace H] [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) (U V : Opens M) (h : V ≤ U) :
    let S : Opens U := ⟨Subtype.val ⁻¹' V, V.isOpen.preimage continuous_subtype_val⟩
    V ≃ₘ^∞⟮I, I⟯ S := by
  intro S
  let f (x : V) : S := ⟨⟨x.val, h x.property⟩, x.property⟩
  let g (x : S) : V := ⟨x.val.val, x.property⟩
  refine
    { toFun := f
      invFun := g
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · apply (ContMDiff.subtypeVal_comp_iff S f).mp
    exact (ContMDiff.subtypeVal_comp_iff U _).mp (contMDiff_subtype_val (U := V))
  · exact (ContMDiff.subtypeVal_comp_iff V g).mp
      ((contMDiff_subtype_val (U := U)).comp (contMDiff_subtype_val (U := S)))

variable {I M N : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  [ChartedSpace (I → ℝ) N] [IsManifold (J (I → ℝ)) ∞ N]

/-- The portion below the upper gluing height. -/
abbrev heightBandLowerOpen {M : Type} [TopologicalSpace M]
    (f : M → ℝ) (hf : Continuous f) (u : ℝ) : Opens M :=
  ⟨f ⁻¹' Iio u, isOpen_Iio.preimage hf⟩

/-- The portion above the lower gluing height. -/
abbrev heightBandUpperOpen {M : Type} [TopologicalSpace M]
    (g : M → ℝ) (hg : Continuous g) (l : ℝ) : Opens M :=
  ⟨g ⁻¹' Ioi l, isOpen_Ioi.preimage hg⟩

set_option maxHeartbeats 14500000 in
omit [DecidableEq I] [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N] in
/-- Glue two specified smooth products over the same regular height interval.
The overlap sends every point of each marked product fiber to the prescribed
corresponding point at the same height. -/
theorem exists_heightBand_open_overlap_of_markedProducts
    (f : M → ℝ) (g : N → ℝ) (hf : Continuous f) (hg : Continuous g)
    {l a u : ℝ} (ha : a ∈ Ioo l u) {d : ℕ}
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) g a d)
    (x₀ : {x // f x = a}) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    let T : Opens ℝ := ⟨Ioo l u, isOpen_Ioo⟩
    let U := heightBandLowerOpen f hf u
    let V := heightBandUpperOpen g hg l
    ∀ (D : {x // f x = a} ≃ₘ^∞⟮J (Fin d → ℝ), J (Fin d → ℝ)⟯ {y // g y = a})
      (D₀ : ({x // f x = a} × T) ≃ₘ^∞⟮(J (Fin d → ℝ)).prod R, J (I → ℝ)⟯
        regularHeightBand f hf l u)
      (D₁ : ({x // g x = a} × T) ≃ₘ^∞⟮(J (Fin d → ℝ)).prod R, J (I → ℝ)⟯
        regularHeightBand g hg l u)
      (_hD₀ : ∀ z, f (D₀ z).val = z.2.val)
      (_hD₁ : ∀ z, g (D₁ z).val = z.2.val)
      (_hCenter₀ : ∀ x : {x // f x = a}, (D₀ (x, ⟨a, ha⟩)).val = x.val)
      (_hCenter₁ : ∀ y : {y // g y = a}, (D₁ (y, ⟨a, ha⟩)).val = y.val),
      ∃ e : OpenPartialHomeomorph U V,
        e.source = {x | l < f x.val} ∧ e.target = {y | g y.val < u} ∧
        ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ e e.source ∧
        ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ e.symm e.target ∧
        (∀ x ∈ e.source, g (e x).val = f x.val) ∧
        (∀ x : U, ∀ h : f x.val = a, (e x).val = (D ⟨x.val, h⟩).val) ∧
        ∀ (x : {x // f x = a}) (t : T), ∃ y : U, y.val = (D₀ (x, t)).val ∧
          y ∈ e.source ∧ (e y).val = (D₁ (D x, t)).val := by
  let := A.chartedSpace
  let := B.chartedSpace
  intro J₀ U V D D₀ D₁ hD₀ hD₁ hCenter₀ hCenter₁
  let P := regularHeightBand f hf l u
  let Q := regularHeightBand g hg l u
  have hPU : P ≤ U := fun _ hx => hx.2
  have hQV : Q ≤ V := fun _ hx => hx.1
  let L := diffeomorphToNestedOpen (J (I → ℝ)) U P hPU
  let R₀ := diffeomorphToNestedOpen (J (I → ℝ)) V Q hQV
  let U₀ : Opens U := ⟨Subtype.val ⁻¹' P, P.isOpen.preimage continuous_subtype_val⟩
  let V₀ : Opens V := ⟨Subtype.val ⁻¹' Q, Q.isOpen.preimage continuous_subtype_val⟩
  let a₀ : J₀ := ⟨a, ha⟩
  let h := D.prodCongr (Diffeomorph.refl R J₀ ∞)
  let E := (L.symm.trans D₀.symm).trans ((h.trans D₁).trans R₀)
  let z₀ : U₀ := L (D₀ (x₀, a₀))
  obtain ⟨e, hES, hET, hEval⟩ :=
    exists_partialDiffeomorph_of_opens_diffeomorph U₀ V₀ ⟨z₀⟩ ⟨E z₀⟩ E
  have hS : (U₀ : Set U) = {x | l < f x.val} := by
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, x.property⟩⟩
  have hT : (V₀ : Set V) = {y | g y.val < u} := by
    ext y
    exact ⟨fun h => h.2, fun h => ⟨y.property, h⟩⟩
  refine ⟨e.toOpenPartialHomeomorph, hES.trans hS, hET.trans hT,
    e.contMDiffOn_toFun, e.contMDiffOn_invFun, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ (U₀ : Set U) := hES ▸ hx
    let z : U₀ := ⟨x, hx'⟩
    let p := D₀.symm (L.symm z)
    have hX : (D₀ p).val = x.val := congrArg Subtype.val (D₀.apply_symm_apply (L.symm z))
    have hF := hD₀ p
    rw [hX] at hF
    have hG := hD₁ (h p)
    have he : (e x).val = (D₁ (h p)).val := congrArg Subtype.val (hEval z)
    change g (e x).val = f x.val
    rw [he, hG, hF]
    rfl
  · intro x hx
    have hx' : x ∈ (U₀ : Set U) := ⟨hx.symm ▸ ha.1, x.property⟩
    let z : U₀ := ⟨x, hx'⟩
    let p : {x // f x = a} := ⟨x.val, hx⟩
    have hL₀ : L (D₀ (p, a₀)) = z :=
      Subtype.ext (Subtype.ext (hCenter₀ p))
    have hP : D₀.symm (L.symm z) = (p, a₀) := by rw [← hL₀, L.symm_apply_apply, D₀.symm_apply_apply]
    have he : (e x).val = (D₁ (h (D₀.symm (L.symm z)))).val := congrArg Subtype.val (hEval z)
    change (e x).val = (D p).val
    rw [he, hP]
    exact hCenter₁ (D p)
  · intro x t
    let z := L (D₀ (x, t))
    have hz : z.val ∈ e.source := hES.symm ▸ z.property
    have he := congrArg Subtype.val (hEval z)
    change (e z.val).val = (D₁ (h (D₀.symm (L.symm z)))).val at he
    change (e (L (D₀ (x, t))).val).val =
      (D₁ (h (D₀.symm (L.symm (L (D₀ (x, t))))))).val at he
    rw [L.symm_apply_apply, D₀.symm_apply_apply] at he
    exact ⟨z.val, rfl, hz, he⟩

set_option maxHeartbeats 14500000 in
/-- Extend a diffeomorphism of marked regular levels to the smooth
overlap between the lower and upper height windows. -/
theorem exists_heightBand_open_overlap_of_markedLevelDiffeomorph
    (f : M → ℝ) (g : N → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f) (hg : ContMDiff (J (I → ℝ)) R ∞ g)
    {l a u : ℝ} (ha : a ∈ Ioo l u) {d : ℕ}
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) g a d)
    (hK : IsCompact (f ⁻¹' Icc l u)) (hL : IsCompact (g ⁻¹' Icc l u))
    (hRf : ∀ x, f x ∈ Icc l u → mfderiv (J (I → ℝ)) R f x ≠ 0)
    (hRg : ∀ y, g y ∈ Icc l u → mfderiv (J (I → ℝ)) R g y ≠ 0)
    (x₀ : {x // f x = a}) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    let U := heightBandLowerOpen f hf.continuous u
    let V := heightBandUpperOpen g hg.continuous l
    ∀ D : {x // f x = a} ≃ₘ^∞⟮J (Fin d → ℝ), J (Fin d → ℝ)⟯ {y // g y = a},
      ∃ e : OpenPartialHomeomorph U V,
        e.source = {x | l < f x.val} ∧ e.target = {y | g y.val < u} ∧
        ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ e e.source ∧
        ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ e.symm e.target ∧
        (∀ x ∈ e.source, g (e x).val = f x.val) ∧
        ∀ x : U, ∀ h : f x.val = a, (e x).val = (D ⟨x.val, h⟩).val := by
  let := A.chartedSpace
  let := B.chartedSpace
  intro U V D
  obtain ⟨D₀, hD₀, hCenter₀⟩ := exists_compactRegularBand_productDiffeomorph f hf ha A hK hRf
  obtain ⟨D₁, hD₁, hCenter₁⟩ := exists_compactRegularBand_productDiffeomorph g hg ha B hL hRg
  obtain ⟨e, hES, hET, he, hei, hHeight, hMark, _⟩ :=
    exists_heightBand_open_overlap_of_markedProducts f g hf.continuous hg.continuous ha A B x₀
      D D₀ D₁ hD₀ hD₁ hCenter₀ hCenter₁
  exact ⟨e, hES, hET, he, hei, hHeight, hMark⟩

end

end Uniruledness.AbelianCover
