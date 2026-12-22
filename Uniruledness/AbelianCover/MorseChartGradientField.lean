import Uniruledness.AbelianCover.QuadraticMorseGradientFlow
import Uniruledness.AbelianCover.CompactUnitHeightVectorField
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-! A globally smooth gradient-like field can agree exactly
with the explicit Morse flow near an isolated critical point. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E V F M : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M] [SigmaCompactSpace M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

/-- The explicit linear gradient-like field, expressed in the
ambient tangent bundle by the inverse Morse chart. -/
def morseChartGradientField (c : OpenPartialHomeomorph M (E × V)) (x : M) :
    TangentSpace (Model F) x :=
  mfderiv (Model (E × V)) (Model F) c.symm (c x) (quadraticMorseGradientField (c x))

theorem contMDiffOn_morseChartGradientField
    (c : OpenPartialHomeomorph M (E × V))
    (hc : ContMDiffOn (Model F) (Model (E × V)) ∞ c c.source)
    (hci : ContMDiffOn (Model (E × V)) (Model F) ∞ c.symm c.target) :
    ContMDiffOn (Model F) ((Model F).prod (Model F)) ∞
      (fun x : M => (⟨x, morseChartGradientField c x⟩ : TangentBundle (Model F) M)) c.source := by
  let e := tangentBundleModelSpaceDiffeomorph (Model (E × V)) ⊤
  let ψ (x : M) : TangentBundle (Model (E × V)) (E × V) :=
    e.symm (c x, quadraticMorseGradientField (c x))
  intro x hx
  have hxT := c.map_source hx
  have hcA := hc.contMDiffAt (c.open_source.mem_nhds hx)
  have hPair := hcA.prodMk (contDiff_quadraticMorseGradientField.contMDiff.contMDiffAt.comp x hcA)
  rw [chartedSpaceSelf_prod] at hPair
  have hψ : ContMDiffAt (Model F) ((Model (E × V)).prod (Model (E × V))) ∞ ψ x :=
    e.symm.contMDiff.contMDiffAt.comp x hPair
  have hciA := hci.contMDiffAt (c.open_target.mem_nhds hxT)
  have hMap : ContMDiffAt ((Model (E × V)).prod (Model (E × V))) ((Model F).prod (Model F)) ∞
      (tangentMap (Model (E × V)) (Model F) c.symm) (ψ x) :=
    hciA.contMDiffAt_tangentMap (by simp)
  apply ContMDiffAt.contMDiffWithinAt
  apply (hMap.comp x hψ).congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem hx] with y hy
  change TotalSpace.mk' F y (morseChartGradientField c y) =
    TotalSpace.mk' F (c.symm (c y)) (morseChartGradientField c y)
  rw [c.left_inv hy]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- A Morse chart carries the positive derivative formula
of its quadratic model back to the ambient height field. -/
theorem mfderiv_morseChartGradientField
    {f : M → ℝ} (hf : ContMDiff (Model F) R ∞ f)
    (c : OpenPartialHomeomorph M (E × V))
    (hci : ContMDiffOn (Model (E × V)) (Model F) ∞ c.symm c.target)
    {h : ℝ} (hQ : ∀ y ∈ c.source, f y = h + quadraticMorseFunction (c y))
    {x : M} (hx : x ∈ c.source) :
    mfderiv (Model F) R f x (morseChartGradientField c x) =
      2 * (‖(c x).1‖ ^ 2 + ‖(c x).2‖ ^ 2) := by
  have hxT := c.map_source hx
  have hEi := (hci.contMDiffAt (c.open_target.mem_nhds hxT)).mdifferentiableAt (by simp)
  have hF := (hf (c.symm (c x))).mdifferentiableAt (by simp)
  have hDer := (mfderiv_eq_fderiv (f := f ∘ c.symm) (x := c x)).symm.trans (mfderiv_comp _ hF hEi)
  have he : (f ∘ c.symm) =ᶠ[𝓝 (c x)] fun z => h + quadraticMorseFunction z := by
    filter_upwards [c.open_target.eventually_mem hxT] with z hz
    change f (c.symm z) = h + quadraticMorseFunction z
    rw [hQ _ (c.map_target hz), c.right_inv hz]
  rw [he.fderiv_eq, fderiv_const_add] at hDer
  have hEv := congrArg (fun L : (E × V) →L[ℝ] ℝ => L (quadraticMorseGradientField (c x))) hDer
  change fderiv ℝ quadraticMorseFunction (c x) (quadraticMorseGradientField (c x)) =
    mfderiv (Model F) R f (c.symm (c x)) (morseChartGradientField c x) at hEv
  rw [c.left_inv hx, fderiv_quadraticMorseFunction_gradientField] at hEv
  exact hEv.symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- The prescribed quadratic field vanishes at the chart center. -/
theorem morseChartGradientField_eq_zero_at_center
    (c : OpenPartialHomeomorph M (E × V)) {p : M} (h₀ : c p = 0) :
    morseChartGradientField (F := F) c p = 0 := by
  rw [morseChartGradientField, h₀, show quadraticMorseGradientField (0 : E × V) = 0 by
    simp [quadraticMorseGradientField]]
  exact map_zero _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- Away from the center, the quadratic field has strictly
positive height slope throughout the chart. -/
theorem mfderiv_morseChartGradientField_pos
    {f : M → ℝ} (hf : ContMDiff (Model F) R ∞ f)
    (c : OpenPartialHomeomorph M (E × V))
    (hci : ContMDiffOn (Model (E × V)) (Model F) ∞ c.symm c.target)
    {p : M} (hp : p ∈ c.source) (h₀ : c p = 0)
    (hQ : ∀ x ∈ c.source, f x = f p + quadraticMorseFunction (c x))
    {x : M} (hx : x ∈ c.source) (hne : x ≠ p) :
    (0 : ℝ) < mfderiv (Model F) R f x (morseChartGradientField c x) := by
  have he : c x ≠ 0 := fun h => hne (c.injOn hx hp (h.trans h₀.symm))
  rw [mfderiv_morseChartGradientField hf c hci hQ hx]
  apply mul_pos (by norm_num)
  by_cases h₁ : (c x).1 = 0
  · have h₂ : (c x).2 ≠ 0 := fun he' => he (Prod.ext h₁ he')
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h₂))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h₁)) (sq_nonneg _)

set_option maxHeartbeats 6200000 in
/-- On a compact band with one critical point, a compactly
supported smooth field agrees with the Morse gradient near
that point and strictly increases the height at every other point. -/
theorem exists_compactMorseBand_gradientLikeField
    {f : M → ℝ} (hf : ContMDiff (Model F) R ∞ f)
    (c : OpenPartialHomeomorph M (E × V))
    (hc : ContMDiffOn (Model F) (Model (E × V)) ∞ c c.source)
    (hci : ContMDiffOn (Model (E × V)) (Model F) ∞ c.symm c.target)
    {p : M} (hp : p ∈ c.source) (h₀ : c p = 0)
    (hQ : ∀ x ∈ c.source, f x = f p + quadraticMorseFunction (c x))
    {l u : ℝ} (hP : f p ∈ Ioo l u) (hK : IsCompact (f ⁻¹' Icc l u))
    (hCrit : ∀ x, f x ∈ Icc l u → mfderiv (Model F) R f x = 0 → x = p) :
    ∃ (C U : Set M) (W : ∀ x : M, TangentSpace (Model F) x),
      IsCompact C ∧ IsOpen U ∧ p ∈ U ∧ U ⊆ c.source ∧
      (∀ x ∉ C, W x = 0) ∧
      ContMDiff (Model F) ((Model F).prod (Model F)) ∞ (fun x => TotalSpace.mk' F x (W x)) ∧
      (∀ x ∈ U, W x = morseChartGradientField c x) ∧ W p = 0 ∧
      ∀ x, f x ∈ Icc l u → x ≠ p → (0 : ℝ) < mfderiv (Model F) R f x (W x) := by
  let K := f ⁻¹' Icc l u
  let O := c.source ∩ f ⁻¹' Ioo l u
  have hO : IsOpen O := c.open_source.inter (isOpen_Ioo.preimage hf.continuous)
  have hpO : p ∈ O := ⟨hp, hP⟩
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace F M
  obtain ⟨U, hU, hPU, hClose, hUC⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := p)) hO (singleton_subset_iff.mpr hpO)
  let A := closure U
  have hpA : p ∈ A := subset_closure (hPU (mem_singleton p))
  have hAK : A ⊆ K := fun x hx => Ioo_subset_Icc_self (hClose hx).2
  have hAU : A ⊆ c.source := hClose.trans inter_subset_left
  have hRegular (x : M) (hx : x ∈ K \ A) : mfderiv (Model F) R f x ≠ 0 :=
    fun he => hx.2 ((hCrit x hx.1 he).symm ▸ hpA)
  have hPos (x : M) (hx : x ∈ c.source) (hne : x ≠ p) :
      (0 : ℝ) < mfderiv (Model F) R f x (morseChartGradientField c x) := by
    exact mfderiv_morseChartGradientField_pos hf c hci hp h₀ hQ hx hne
  obtain ⟨C, W, hC, hOff, hW, hSlope, hMatch⟩ :=
    exists_compactlySupported_heightVectorField_matching_convex f hf
      (convex_Ioi (𝕜 := ℝ) (0 : ℝ)) (show (1 : ℝ) ∈ Ioi 0 by norm_num)
      hK isClosed_closure hAK c.open_source hAU hRegular (morseChartGradientField c)
      (contMDiffOn_morseChartGradientField c hc hci)
      (fun x hx => hPos x hx.1.1 (fun he => hx.2 (he.symm ▸ hpA)))
  refine ⟨C, U, W, hC, hU, hPU (mem_singleton _), subset_closure.trans hAU,
    hOff, hW, fun x hx => hMatch x (subset_closure hx), ?_, ?_⟩
  · exact (hMatch p hpA).trans (morseChartGradientField_eq_zero_at_center (F := F) c h₀)
  · intro x hx hne
    by_cases hA : x ∈ A
    · rw [hMatch x hA]
      exact hPos x (hAU hA) hne
    · exact hSlope x ⟨hx, hA⟩

end

end Uniruledness.AbelianCover
