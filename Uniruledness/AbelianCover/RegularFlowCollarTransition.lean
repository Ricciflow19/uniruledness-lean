import Uniruledness.AbelianCover.RegularBandSpecifiedFlowProduct
import Uniruledness.AbelianCover.RegularHeightChartFlowLift

/-! Matching marked levels identifies entire regular flow collars,
including their normalized height directions. -/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ
private abbrev XModel (d : ℕ) := J (Fin d → ℝ)
private abbrev HModel (d : ℕ) := (XModel d).prod R

variable {I M N : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace (I → ℝ) N] [IsManifold (J (I → ℝ)) ∞ N]

private theorem verticalPath_hasMFDerivAt
    {X : Type} [TopologicalSpace X] {d : ℕ} [ChartedSpace (Fin d → ℝ) X]
    (x : X) (t : ℝ) :
    HasMFDerivAt R (HModel d) (fun s : ℝ => (x, s)) t
      (ContinuousLinearMap.inr ℝ (Fin d → ℝ) ℝ) := by
  have h₀ : HasMFDerivAt R (XModel d) (fun _ : ℝ => x) t 0 := hasMFDerivAt_const _ _
  have h₁ : HasMFDerivAt R R (id : ℝ → ℝ) t (ContinuousLinearMap.id ℝ ℝ) := hasMFDerivAt_id _
  exact (h₀.prodMk h₁).congr_mfderiv (ContinuousLinearMap.ext fun _ => rfl)

set_option maxHeartbeats 10200000 in
omit [DecidableEq I] [T2Space M] [IsManifold (J (I → ℝ)) ∞ M]
  [T2Space N] [IsManifold (J (I → ℝ)) ∞ N] in
/-- A transition matching the height fibers of two product charts also
carries the vertical unit direction of one chart to that of the other. -/
theorem mfderiv_transition_eq_of_matching_height_products
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {d : ℕ}
    [ChartedSpace (Fin d → ℝ) X] [ChartedSpace (Fin d → ℝ) Y]
    (D : X → Y) (C₀ : OpenPartialHomeomorph (X × ℝ) M)
    (C₁ : OpenPartialHomeomorph (Y × ℝ) N)
    (hC₀ : ContMDiffOn (HModel d) (J (I → ℝ)) ∞ C₀ C₀.source)
    (hC₁ : ContMDiffOn (HModel d) (J (I → ℝ)) ∞ C₁ C₁.source)
    (e : OpenPartialHomeomorph M N)
    (he : ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ e e.source)
    (hSub : C₀.target ⊆ e.source)
    (hTrack : ∀ z ∈ C₀.source, (D z.1, z.2) ∈ C₁.source ∧ e (C₀ z) = C₁ (D z.1, z.2))
    (x : M) (hx : x ∈ C₀.target) :
    mfderiv (J (I → ℝ)) (J (I → ℝ)) e x
      (regularHeightChartLift (D := Fin d → ℝ) C₀ x) =
        regularHeightChartLift (D := Fin d → ℝ) C₁ (e x) := by
  let z := C₀.symm x
  have hz : z ∈ C₀.source := C₀.map_target hx
  have hxBack : C₀ z = x := C₀.right_inv hx
  have hR := hTrack z hz
  have hYBack : C₁ (D z.1, z.2) = e x := hR.2.symm.trans (congrArg e hxBack)
  have hZBack : C₁.symm (e x) = (D z.1, z.2) := hYBack ▸ C₁.left_inv hR.1
  have hC₀' := ((hC₀.contMDiffAt (C₀.open_source.mem_nhds hz)).mdifferentiableAt (by simp)).hasMFDerivAt.comp
    z.2 (verticalPath_hasMFDerivAt z.1 z.2)
  have hC₁' := ((hC₁.contMDiffAt (C₁.open_source.mem_nhds hR.1)).mdifferentiableAt (by simp)).hasMFDerivAt.comp
    z.2 (verticalPath_hasMFDerivAt (D z.1) z.2)
  have hE' : MDifferentiableAt (J (I → ℝ)) (J (I → ℝ)) e (C₀ z) :=
    hxBack.symm ▸ (he.contMDiffAt (e.open_source.mem_nhds (hSub hx))).mdifferentiableAt (by simp)
  have hDE := (hE'.hasMFDerivAt.comp z.2 hC₀').mfderiv
  have hNear : e ∘ (C₀ ∘ fun t : ℝ => (z.1, t)) =ᶠ[𝓝 z.2] C₁ ∘ fun t : ℝ => (D z.1, t) := by
    have hMem : ContinuousAt (fun t : ℝ => (z.1, t)) z.2 :=
      continuousAt_const.prodMk continuousAt_id
    have hEventually : ∀ᶠ t in 𝓝 z.2, (z.1, t) ∈ C₀.source :=
      hMem.preimage_mem_nhds (C₀.open_source.mem_nhds hz)
    exact hEventually.mono (fun t ht => (hTrack (z.1, t) ht).2)
  rw [hNear.mfderiv_eq, hC₁'.mfderiv] at hDE
  have hUnit := congrArg (fun L : ℝ →L[ℝ] (I → ℝ) => L 1) hDE.symm
  change mfderiv (J (I → ℝ)) (J (I → ℝ)) e (C₀ z)
    (regularHeightChartLift (D := Fin d → ℝ) C₀ x) =
      mfderiv (HModel d) (J (I → ℝ)) C₁ (D z.1, z.2) (0, 1) at hUnit
  rw [hxBack] at hUnit
  exact hUnit.trans (by unfold regularHeightChartLift; rw [hZBack])

set_option maxHeartbeats 15500000 in
/-- Match the collars of two specified flows. Their original height
derivatives may differ. After division by those derivatives the vector
fields agree under the smooth transition. -/
theorem exists_regularFlowCollarTransition
    (f : M → ℝ) (g : N → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (hg : ContMDiff (J (I → ℝ)) R ∞ g)
    (A : CompactGradientLikeFlow (D := I → ℝ) f)
    (B : CompactGradientLikeFlow (D := I → ℝ) g)
    {l a u : ℝ} (ha : a ∈ Ioo l u) {d : ℕ}
    (A₀ : RegularLevelAtlas (I := I) f a d) (B₀ : RegularLevelAtlas (I := I) g a d)
    (hK : IsCompact (f ⁻¹' Icc l u)) (hL : IsCompact (g ⁻¹' Icc l u))
    (hPosA : ∀ x, f x ∈ Icc l u → (0 : ℝ) < mfderiv (J (I → ℝ)) R f x (A.field x))
    (hPosB : ∀ y, g y ∈ Icc l u → (0 : ℝ) < mfderiv (J (I → ℝ)) R g y (B.field y))
    (x₀ : {x // f x = a}) :
    letI := A₀.chartedSpace
    letI := B₀.chartedSpace
    let s₀ (x : M) : ℝ := mfderiv (J (I → ℝ)) R f x (A.field x)
    let s₁ (y : N) : ℝ := mfderiv (J (I → ℝ)) R g y (B.field y)
    ∀ D : {x // f x = a} ≃ₘ^∞⟮XModel d, XModel d⟯ {y // g y = a},
      ∃ e : OpenPartialHomeomorph M N,
        e.source = f ⁻¹' Ioo l u ∧ e.target = g ⁻¹' Ioo l u ∧
        ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ e e.source ∧
        ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ e.symm e.target ∧
        (∀ x ∈ e.source, g (e x) = f x) ∧ (∀ x : {x // f x = a}, e x.val = (D x).val) ∧
        ∀ x ∈ e.source,
          mfderiv (J (I → ℝ)) (J (I → ℝ)) e x ((s₀ x)⁻¹ • A.field x) =
            (s₁ (e x))⁻¹ • B.field (e x) := by
  let := A₀.chartedSpace
  let := B₀.chartedSpace
  intro s₀ s₁ D
  let X := {x // f x = a}
  let Y := {y // g y = a}
  let : Nonempty X := ⟨x₀⟩
  let : Nonempty Y := ⟨D x₀⟩
  obtain ⟨C₀, τ₀, hS₀, hT₀, hC₀, hCi₀, hτ₀, hOrbit₀, hH₀, _, hMark₀⟩ :=
    exists_regularBand_orbitChart f hf A.field A.smooth_field A.flow A.smooth_flow
      A.flow_zero A.integral_curve A.flow_add A.nonnegative_height hK hPosA ha A₀
  obtain ⟨C₁, τ₁, hS₁, hT₁, hC₁, hCi₁, hτ₁, hOrbit₁, hH₁, _, hMark₁⟩ :=
    exists_regularBand_orbitChart g hg B.field B.smooth_field B.flow B.smooth_flow
      B.flow_zero B.integral_curve B.flow_add B.nonnegative_height hL hPosB ha B₀
  let P₀ : PartialDiffeomorph (HModel d) (J (I → ℝ)) (X × ℝ) M ∞ := {
    toPartialEquiv := C₀.toPartialEquiv
    open_source := C₀.open_source
    open_target := C₀.open_target
    contMDiffOn_toFun := hC₀
    contMDiffOn_invFun := hCi₀ }
  let P₁ : PartialDiffeomorph (HModel d) (J (I → ℝ)) (Y × ℝ) N ∞ := {
    toPartialEquiv := C₁.toPartialEquiv
    open_source := C₁.open_source
    open_target := C₁.open_target
    contMDiffOn_toFun := hC₁
    contMDiffOn_invFun := hCi₁ }
  let L := D.prodCongr (Diffeomorph.refl R ℝ ∞)
  let E := (P₀.symm.trans L.toPartialDiffeomorph).trans P₁
  let e := E.toOpenPartialHomeomorph
  have hForward (z : X × ℝ) (hz : z ∈ C₀.source) : (D z.1, z.2) ∈ C₁.source := by
    rw [hS₀] at hz
    exact hS₁.symm ▸ ⟨mem_univ _, hz.2⟩
  have hBackward (z : Y × ℝ) (hz : z ∈ C₁.source) : (D.symm z.1, z.2) ∈ C₀.source := by
    rw [hS₁] at hz
    exact hS₀.symm ▸ ⟨mem_univ _, hz.2⟩
  have hSrc : e.source = C₀.target := by
    ext x
    change ((x ∈ C₀.target ∧ C₀.symm x ∈ univ) ∧ (D (C₀.symm x).1, (C₀.symm x).2) ∈ C₁.source) ↔ _
    exact ⟨fun hx => hx.1.1, fun hx => ⟨⟨hx, mem_univ _⟩, hForward _ (C₀.map_target hx)⟩⟩
  have hTgt : e.target = C₁.target := by
    ext y
    change (y ∈ C₁.target ∧ (C₁.symm y ∈ univ ∧
      (D.symm (C₁.symm y).1, (C₁.symm y).2) ∈ C₀.source)) ↔ _
    exact ⟨fun hy => hy.1, fun hy => ⟨hy, mem_univ _, hBackward _ (C₁.map_target hy)⟩⟩
  have hTrack (z : X × ℝ) (hz : z ∈ C₀.source) :
      (D z.1, z.2) ∈ C₁.source ∧ e (C₀ z) = C₁ (D z.1, z.2) := by
    refine ⟨hForward z hz, ?_⟩
    change C₁ (D (C₀.symm (C₀ z)).1, (C₀.symm (C₀ z)).2) = _
    rw [C₀.left_inv hz]
  refine ⟨e, hSrc.trans hT₀, hTgt.trans hT₁, E.contMDiffOn_toFun, E.contMDiffOn_invFun, ?_, ?_, ?_⟩
  · intro x hx
    have hx₀ := hSrc ▸ hx
    let z := C₀.symm x
    have hz := C₀.map_target hx₀
    calc
      g (e x) = g (C₁ (D z.1, z.2)) := congrArg g ((congrArg e (C₀.right_inv hx₀)).symm.trans (hTrack z hz).2)
      _ = z.2 := hH₁ _ (hTrack z hz).1
      _ = f x := (hH₀ z hz).symm.trans (congrArg f (C₀.right_inv hx₀))
  · intro x
    have hx : (x, a) ∈ C₀.source := hS₀.symm ▸ ⟨mem_univ _, ha⟩
    exact ((congrArg e (hMark₀ x)).symm.trans (hTrack (x, a) hx).2).trans (hMark₁ (D x))
  · intro x hx
    have hx₀ : x ∈ C₀.target := hSrc ▸ hx
    have hx₁ : e x ∈ C₁.target := hTgt ▸ e.map_source hx
    have hTime₀ : ContMDiffOn (HModel d) R ∞ (fun z : X × ℝ => τ₀ (z.1.val, z.2)) C₀.source :=
      hτ₀.comp ((A₀.contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
        (fun z hz => by
          have hFirst : f z.1.val ∈ Ioo l u := z.1.property.symm ▸ ha
          have hSecond : z ∈ (univ : Set X) ×ˢ Ioo l u := hS₀ ▸ hz
          exact ⟨hFirst, hSecond.2⟩)
    have hTime₁ : ContMDiffOn (HModel d) R ∞ (fun z : Y × ℝ => τ₁ (z.1.val, z.2)) C₁.source :=
      hτ₁.comp ((B₀.contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
        (fun z hz => by
          have hFirst : g z.1.val ∈ Ioo l u := z.1.property.symm ▸ ha
          have hSecond : z ∈ (univ : Set Y) ×ˢ Ioo l u := hS₁ ▸ hz
          exact ⟨hFirst, hSecond.2⟩)
    have hBand₀ : x ∈ f ⁻¹' Ioo l u := hT₀ ▸ hx₀
    have hBand₁ : e x ∈ g ⁻¹' Ioo l u := hT₁ ▸ hx₁
    have hLift₀ := regularHeightChartLift_eq_normalized_field_of_orbitChart f hf A.field A.flow
      A.integral_curve C₀ hC₀ hH₀ Subtype.val (fun z => τ₀ (z.1.val, z.2))
      hTime₀ hOrbit₀ hx₀ (hPosA x (Ioo_subset_Icc_self hBand₀))
    have hLift₁ := regularHeightChartLift_eq_normalized_field_of_orbitChart g hg B.field B.flow
      B.integral_curve C₁ hC₁ hH₁ Subtype.val (fun z => τ₁ (z.1.val, z.2))
      hTime₁ hOrbit₁ hx₁ (hPosB (e x) (Ioo_subset_Icc_self hBand₁))
    dsimp [s₀, s₁]
    rw [← hLift₀, ← hLift₁]
    exact mfderiv_transition_eq_of_matching_height_products D C₀ C₁ hC₀ hC₁ e E.contMDiffOn_toFun
      (fun _ h => hSrc.symm ▸ h) hTrack x hx₀

end

end Uniruledness.AbelianCover
