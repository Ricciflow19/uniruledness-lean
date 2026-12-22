import Uniruledness.AbelianCover.SmoothTransverseFlowHeight

/-! Extend a chart on a regular height slice along the
orbits which reach their new heights transversely. -/

namespace Uniruledness.AbelianCover

open Bundle Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D Z M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)
private abbrev R := Model ℝ
private abbrev Q (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := R.prod (Model Z)

set_option maxHeartbeats 6200000 in
/-- A slice chart of a positive-slope regular point extends
to all transverse hits of its slice. The chart can cross
levels containing critical points elsewhere on the manifold. -/
theorem exists_transverse_orbit_flow_chart
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞
      (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    (C : OpenPartialHomeomorph (ℝ × Z) M)
    (hC : ContMDiffOn (Q Z) (Model D) ∞ C C.source)
    (hCi : ContMDiffOn (Model D) (Q Z) ∞ C.symm C.target)
    (hHeight : ∀ z ∈ C.source, f (C z) = z.1) (b : ℝ) :
    let D₀ := transverseFlowHeightDomain f W Φ
    let S (y : M) : ℝ := mfderiv (Model D) R f y (W y)
    ∃ T : OpenPartialHomeomorph (ℝ × Z) M,
      T.source = {z | (b, z.2) ∈ C.source ∧ 0 < S (C (b, z.2)) ∧ (C (b, z.2), z.1) ∈ D₀} ∧
      ContMDiffOn (Q Z) (Model D) ∞ T T.source ∧
      ContMDiffOn (Model D) (Q Z) ∞ T.symm T.target ∧
      (∀ z ∈ T.source, f (T z) = z.1) ∧
      ∀ z ∈ T.source, ∀ t, f (Φ (C (b, z.2), t)) = z.1 → T z = Φ (C (b, z.2), t) := by
  dsimp only
  let S (y : M) : ℝ := mfderiv (Model D) R f y (W y)
  let D₀ := transverseFlowHeightDomain f W Φ
  obtain ⟨hD₀, τ, hτ, hHit, hReturn⟩ :=
    exists_smooth_transverse_flow_height_time f hf W hW Φ hΦ hZero hFlow hAdd hNonneg
  let K (z : M × ℝ) := Φ (z.1, τ z)
  let base (z : ℝ × Z) := C (b, z.2)
  let P (z : ℝ × Z) := (base z, z.1)
  let U₀ : Set (ℝ × Z) := {z | (b, z.2) ∈ C.source}
  have hU₀ : IsOpen U₀ :=
    (continuous_const.prodMk continuous_snd).isOpen_preimage _ C.open_source
  have hBase : ContMDiffOn (Q Z) (Model D) ∞ base U₀ :=
    hC.comp (contMDiffOn_const.prodMk contMDiff_snd.contMDiffOn) (fun _ h => h)
  have hP : ContMDiffOn (Q Z) ((Model D).prod R) ∞ P U₀ :=
    hBase.prodMk contMDiff_fst.contMDiffOn
  have hS := continuous_morse_height_slope f hf W hW
  let U : Set (ℝ × Z) := {z | z ∈ U₀ ∧ 0 < S (base z) ∧ P z ∈ D₀}
  have hU : IsOpen U := by
    have hS' : ContinuousOn (S ∘ base) U₀ := hS.comp_continuousOn hBase.continuousOn
    have hPos := hS'.isOpen_inter_preimage hU₀ (isOpen_Ioi (a := (0 : ℝ)))
    have hDomain := hP.continuousOn.isOpen_inter_preimage hU₀ hD₀
    convert hPos.inter hDomain using 1
    ext z
    simp only [U, mem_ofPred_eq, mem_inter_iff, mem_preimage, Function.comp_apply, mem_Ioi]
    tauto
  let B (y : M) := (y, b)
  let V₀ := B ⁻¹' D₀
  have hB : ContMDiff (Model D) ((Model D).prod R) ∞ B :=
    contMDiff_id.prodMk contMDiff_const
  have hV₀ := hB.continuous.isOpen_preimage _ hD₀
  have hK : ContMDiffOn ((Model D).prod R) (Model D) ∞ K D₀ :=
    hΦ.comp_contMDiffOn (contMDiff_fst.contMDiffOn.prodMk hτ)
  let V : Set M := {y | y ∈ V₀ ∧ 0 < S y ∧ K (B y) ∈ C.target}
  have hV : IsOpen V := by
    have hKB := (hK.comp hB.contMDiffOn (fun y hy => hy)).continuousOn
    have hDom := hKB.isOpen_inter_preimage hV₀ C.open_target
    have hPositive : IsOpen {y : M | 0 < S y} := isOpen_lt continuous_const hS
    convert hDom.inter hPositive using 1
    ext y
    simp only [V, mem_ofPred_eq, mem_inter_iff, mem_preimage, Function.comp_apply]
    tauto
  let go (z : ℝ × Z) := K (P z)
  let back (y : M) := (f y, (C.symm (K (B y))).2)
  have hGo : ∀ z ∈ U, f (go z) = z.1 := fun z hz => (hHit (P z) hz.2.2).1
  have hKB (y : M) (hy : y ∈ V) : C.symm (K (B y)) = (b, (back y).2) := by
    have hAt := hHeight _ (C.map_target hy.2.2)
    rw [C.right_inv hy.2.2, (hHit (B y) hy.1).1] at hAt
    exact Prod.ext hAt.symm rfl
  have hUBase (z : ℝ × Z) (hz : z ∈ U) : f (base z) = b := hHeight _ hz.1
  have hGoReturn (z : ℝ × Z) (hz : z ∈ U) : B (go z) ∈ D₀ ∧ K (B (go z)) = base z := by
    have he := hReturn (P z) hz.2.2 hz.2.1
    change (go z, f (base z)) ∈ D₀ ∧ K (go z, f (base z)) = base z at he
    simpa only [hUBase z hz, B] using he
  have hMap : MapsTo go U V := by
    intro z hz
    obtain ⟨hMem, he⟩ := hGoReturn z hz
    exact ⟨hMem, (hHit (P z) hz.2.2).2.1, he.symm ▸ C.map_source hz.1⟩
  have hLeft : LeftInvOn back go U := by
    intro z hz
    have hReturnEq := (hGoReturn z hz).2
    have hW' : (C.symm (K (B (go z)))).2 = z.2 := by
      rw [hReturnEq]
      change (C.symm (C (b, z.2))).2 = z.2
      rw [C.left_inv hz.1]
    exact Prod.ext (hGo z hz) hW'
  have hBackBase (y : M) (hy : y ∈ V) : base (back y) = K (B y) := by
    change C (b, (back y).2) = K (B y)
    rw [← hKB y hy, C.right_inv hy.2.2]
  have hBackReturn (y : M) (hy : y ∈ V) : P (back y) ∈ D₀ ∧ go (back y) = y := by
    have hEq : P (back y) = (K (B y), f y) :=
      Prod.ext (hBackBase y hy) rfl
    have he := hReturn (B y) hy.1 hy.2.1
    exact ⟨hEq.symm ▸ he.1, (congrArg K hEq).trans he.2⟩
  have hMapBack : MapsTo back V U := by
    intro y hy
    refine ⟨?_, ?_, (hBackReturn y hy).1⟩
    · change (b, (back y).2) ∈ C.source
      rw [← hKB y hy]
      exact C.map_target hy.2.2
    · rw [hBackBase y hy]
      exact (hHit (B y) hy.1).2.1
  have hGoSm : ContMDiffOn (Q Z) (Model D) ∞ go U :=
    hK.comp (hP.mono (fun _ hz => hz.1)) (fun _ hz => hz.2.2)
  have hBackSm : ContMDiffOn (Model D) (Q Z) ∞ back V := by
    have hKB' : ContMDiffOn (Model D) (Model D) ∞ (K ∘ B) V :=
      hK.comp hB.contMDiffOn (fun _ hy => hy.1)
    exact hf.contMDiffOn.prodMk (contMDiff_snd.comp_contMDiffOn (hCi.comp hKB' (fun _ hy => hy.2.2)))
  let T : OpenPartialHomeomorph (ℝ × Z) M :=
    { toFun := go
      invFun := back
      source := U
      target := V
      map_source' := hMap
      map_target' := hMapBack
      left_inv' := hLeft
      right_inv' := fun y hy => (hBackReturn y hy).2
      open_source := hU
      open_target := hV
      continuousOn_toFun := hGoSm.continuousOn
      continuousOn_invFun := hBackSm.continuousOn }
  refine ⟨T, rfl, hGoSm, hBackSm, hGo, fun z hz t ht => ?_⟩
  have he := (hHit (P z) hz.2.2).2.2 t ht
  change Φ (base z, τ (P z)) = Φ (base z, t)
  rw [← he]

set_option maxHeartbeats 5800000 in
/-- A compact segment of one positive-slope orbit has a
uniform-width height tube centered on that segment. -/
theorem exists_centered_transverse_orbit_flow_tube
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞
      (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    (C : OpenPartialHomeomorph (ℝ × Z) M)
    (hC : ContMDiffOn (Q Z) (Model D) ∞ C C.source)
    (hCi : ContMDiffOn (Model D) (Q Z) ∞ C.symm C.target)
    (hHeight : ∀ z ∈ C.source, f (C z) = z.1) {b : ℝ} (hb : (b, 0) ∈ C.source)
    (hB : (0 : ℝ) < mfderiv (Model D) R f (C (b, 0)) (W (C (b, 0))))
    {K : Set ℝ} (hK : IsCompact K) (γ : ℝ → M)
    (hOrbit : ∀ s ∈ K, ∃ t, γ s = Φ (C (b, 0), t))
    (hLevel : ∀ s ∈ K, f (γ s) = s)
    (hPositive : ∀ s ∈ K, (0 : ℝ) < mfderiv (Model D) R f (γ s) (W (γ s))) :
    ∃ (r : ℝ) (U : Set ℝ) (T : OpenPartialHomeomorph (ℝ × Z) M),
      0 < r ∧ IsOpen U ∧ K ⊆ U ∧ T.source = U ×ˢ ball 0 r ∧
      ContMDiffOn (Q Z) (Model D) ∞ T T.source ∧
      ContMDiffOn (Model D) (Q Z) ∞ T.symm T.target ∧
      (∀ z ∈ T.source, f (T z) = z.1) ∧ ∀ s ∈ K, T (s, 0) = γ s := by
  obtain ⟨T, hTS, hT, hTi, hF, hTFlow⟩ :=
    exists_transverse_orbit_flow_chart f hf W hW Φ hΦ hZero hFlow hAdd hNonneg C hC hCi hHeight b
  have hAxis (s : ℝ) (hs : s ∈ K) : (s, 0) ∈ T.source ∧ T (s, 0) = γ s := by
    obtain ⟨t, ht⟩ := hOrbit s hs
    have hHit : f (Φ (C (b, 0), t)) = s := ht ▸ hLevel s hs
    have hIn : (s, (0 : Z)) ∈ T.source := by
      rw [hTS]
      exact ⟨hb, hB, ⟨t, hHit, ht ▸ hPositive s hs⟩⟩
    exact ⟨hIn, (hTFlow (s, 0) hIn t hHit).trans ht.symm⟩
  have hKT : K ×ˢ ({0} : Set Z) ⊆ T.source := by
    rintro ⟨s, w⟩ ⟨hs, hw⟩
    change w = 0 at hw
    subst w
    exact (hAxis s hs).1
  obtain ⟨U, B, hU, hB', hKU, h₀B, hUB⟩ :=
    generalized_tube_lemma hK isCompact_singleton T.open_source hKT
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp (hB'.mem_nhds (h₀B (mem_singleton _)))
  let S := T.restrOpen (U ×ˢ ball 0 r) (hU.prod isOpen_ball)
  have hS : S.source = U ×ˢ ball 0 r :=
    inter_eq_right.mpr ((prod_mono Subset.rfl hrB).trans hUB)
  exact ⟨r, U, S, hr, hU, hKU, hS, hT.mono inter_subset_left, hTi.mono inter_subset_left,
    fun z hz => hF z hz.1, fun s hs => (hAxis s hs).2⟩

end

end Uniruledness.AbelianCover
