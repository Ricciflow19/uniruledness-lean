import Uniruledness.AbelianCover.GradientFieldIsotopyInRegularBand

/-! The flow of the modified gradient field follows the
vertical lines of the new regular-height chart. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D E N M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace D N] [IsManifold 𝓘(ℝ, D) ∞ N] [T2Space N]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ
private abbrev ProductModel (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := (Model D).prod R

/-- An open order-connected subset of the real line contains an
open interval around any two of its points. -/
theorem exists_open_interval_of_isOpen_ordConnected
    {U : Set ℝ} (hU : IsOpen U) (hOrd : OrdConnected U) {s t : ℝ}
    (hs : s ∈ U) (ht : t ∈ U) :
    ∃ a b : ℝ, s ∈ Ioo a b ∧ t ∈ Ioo a b ∧ Ioo a b ⊆ U := by
  have hLow : min s t ∈ U := by
    rcases le_total s t with h | h
    · simpa only [min_eq_left h] using hs
    · simpa only [min_eq_right h] using ht
  have hHigh : max s t ∈ U := by
    rcases le_total s t with h | h
    · simpa only [max_eq_right h] using ht
    · simpa only [max_eq_left h] using hs
  obtain ⟨a₀, a₁, hA, hAV⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hLow)
  obtain ⟨b₀, b₁, hB, hBV⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hHigh)
  obtain ⟨a, ha₁, ha₂⟩ := exists_between hA.1
  obtain ⟨b, hb₁, hb₂⟩ := exists_between hB.2
  refine ⟨a, b, ⟨ha₂.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hb₁⟩,
    ⟨ha₂.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hb₁⟩, ?_⟩
  exact Ioo_subset_Icc_self.trans (hOrd.out (hAV ⟨ha₁, ha₂.trans hA.2⟩)
    (hBV ⟨hB.1.trans hb₁, hb₂⟩))

set_option maxHeartbeats 5400000 in
/-- The transverse coordinate of an orbit of a scaled vertical
lift is constant for as long as the orbit remains in the chart. -/
theorem regularHeightChartLift_orbit_first_coordinate_eq
    (C : OpenPartialHomeomorph (N × ℝ) M)
    (hC : ContMDiffOn (ProductModel D) (Model E) ∞ C C.source)
    (hCi : ContMDiffOn (Model E) (ProductModel D) ∞ C.symm C.target)
    (V : ∀ x : M, TangentSpace (Model E) x) (slope : M → ℝ)
    (hV : ∀ x ∈ C.target, V x = slope x • regularHeightChartLift (D := D) (E := E) C x)
    (Φ : M × ℝ → M)
    (hFlow : ∀ x, IsMIntegralCurve (I := Model E) (fun t => Φ (x, t)) V)
    (x : M) {a b s : ℝ} (hs : s ∈ Ioo a b)
    (hStay : ∀ t ∈ Ioo a b, Φ (x, t) ∈ C.target) :
    ∀ t ∈ Ioo a b, (C.symm (Φ (x, t))).1 = (C.symm (Φ (x, s))).1 := by
  let γ (t : ℝ) := (C.symm (Φ (x, t))).1
  let zeroField (p : N) : TangentSpace (Model D) p := 0
  have hγ : IsMIntegralCurveOn (I := Model D) γ zeroField (Ioo a b) := by
    intro t ht
    let y := Φ (x, t)
    let z := C.symm y
    have hy : y ∈ C.target := hStay t ht
    have hz : z ∈ C.source := C.map_target hy
    have hAt := (hC.contMDiffAt (C.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
    have hAi := (hCi.contMDiffAt (C.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
    have hInverse : (mfderiv (Model E) (ProductModel D) C.symm y).comp
        (mfderiv (ProductModel D) (Model E) C z) = ContinuousLinearMap.id ℝ (D × ℝ) := by
      have h := mfderiv_comp z ((C.right_inv hy).symm ▸ hAi) hAt
      have hEq : C.symm ∘ C =ᶠ[𝓝 z] (id : N × ℝ → N × ℝ) :=
        (C.open_source.eventually_mem hz).mono (fun w hw => C.left_inv hw)
      rw [hEq.mfderiv_eq, mfderiv_id] at h
      have h' := h.symm
      change (mfderiv (Model E) (ProductModel D) C.symm (C z)).comp
        (mfderiv (ProductModel D) (Model E) C z) = ContinuousLinearMap.id ℝ (D × ℝ) at h'
      rwa [show C z = y from C.right_inv hy] at h'
    let L := mfderiv (Model E) (ProductModel D) C.symm y
    let J := (1 : ℝ →L[ℝ] ℝ).smulRight (V y)
    have hVert (r : ℝ) : (L.comp J) r = (0, r * slope y) := by
      have hEval := congrArg (fun K : (D × ℝ) →L[ℝ] (D × ℝ) => K (0, 1)) hInverse
      change L (regularHeightChartLift (D := D) (E := E) C y) = (0, 1) at hEval
      change L (((1 : ℝ →L[ℝ] ℝ) r) • V y) = _
      rw [one_apply_eq_self, hV y hy, map_smul, map_smul, hEval]
      change r • (slope y • ((0 : D), (1 : ℝ))) = ((0 : D), r * slope y)
      rw [smul_smul]
      exact Prod.ext (smul_zero _) (mul_one _)
    have hD : HasMFDerivAt R (ProductModel D) (C.symm ∘ fun t => Φ (x, t)) t (L.comp J) :=
      hAi.hasMFDerivAt.comp t (hFlow x t)
    have hFirst := (hasMFDerivAt_fst (I := Model D) (I' := R) z).comp t hD
    have hNull : (ContinuousLinearMap.fst ℝ D ℝ).comp (L.comp J) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (zeroField (γ t)) := by
      apply ContinuousLinearMap.ext
      intro r
      change ((L.comp J) r).1 = _
      rw [hVert]
      rw [show zeroField (γ t) = 0 from rfl, ContinuousLinearMap.smulRight_zero]
      change (0 : D) = (0 : ℝ →L[ℝ] D) r
      rfl
    exact (hFirst.congr_mfderiv hNull).hasMFDerivWithinAt
  have hConst := isMIntegralCurve_const (I := Model D) (v := zeroField)
    (show zeroField (γ s) = 0 from rfl)
  have hZ : ContMDiff (Model D) ((Model D).prod (Model D)) 1
      (fun p : N => TotalSpace.mk' D p (zeroField p)) :=
    contMDiff_zeroSection ℝ (TangentSpace (M := N) (Model D))
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hs hZ
    hγ (hConst.isMIntegralCurveOn _) rfl

variable [FiniteDimensional ℝ E]

set_option maxHeartbeats 5000000 in
/-- In the modified chart, the globally defined flow crosses
each target level at the point with the original transverse
coordinate. -/
theorem exists_flow_level_transport_along_regularHeightChart
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f)
    (V : ∀ x : M, TangentSpace (Model E) x)
    (hV : ContMDiff (Model E) ((Model E).prod (Model E)) ∞ (fun x => TotalSpace.mk' E x (V x)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model E).prod R) (Model E) ∞ Φ)
    (hZero : ∀ x, Φ (x, 0) = x)
    (hFlow : ∀ x, IsMIntegralCurve (I := Model E) (fun t => Φ (x, t)) V)
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model E) R f x (V x))
    {l u : ℝ} (hK : IsCompact (f ⁻¹' Icc l u))
    (hPos : ∀ x, f x ∈ Icc l u → (0 : ℝ) < mfderiv (Model E) R f x (V x))
    (C : OpenPartialHomeomorph (N × ℝ) M)
    (hCS : C.source = (univ : Set N) ×ˢ Ioo l u) (hCT : C.target = f ⁻¹' Ioo l u)
    (hC : ContMDiffOn (ProductModel D) (Model E) ∞ C C.source)
    (hCi : ContMDiffOn (Model E) (ProductModel D) ∞ C.symm C.target)
    (hHeight : ∀ z ∈ C.source, f (C z) = z.2)
    (slope : M → ℝ)
    (hLift : ∀ x ∈ C.target, V x = slope x • regularHeightChartLift (D := D) (E := E) C x)
    (y : N) {a b : ℝ} (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u) :
    ∃ t : ℝ, Φ (C (y, a), t) = C (y, b) := by
  let x := C (y, a)
  have hIn (s : ℝ) (hs : s ∈ Ioo l u) : (y, s) ∈ C.source := hCS.symm ▸ ⟨mem_univ _, hs⟩
  have hx : f x ∈ Ioo l u := (hHeight _ (hIn a ha)).symm ▸ ha
  obtain ⟨τ, _, hτ⟩ := exists_smooth_flow_targetLevel_time f hf V hV Φ hΦ hZero hFlow hNonneg hK hPos
  let t := τ (x, b)
  have ht : f (Φ (x, t)) = b := (hτ x b hx hb).1
  let g (s : ℝ) := f (Φ (x, s))
  have hg' (s : ℝ) : HasDerivAt g (mfderiv (Model E) R f (Φ (x, s)) (V (Φ (x, s)))) s :=
    hasDerivAt_height_along_integralCurve f (hf.mdifferentiable (by simp)) V (hFlow x) s
  have hDiff : Differentiable ℝ g := fun s => (hg' s).differentiableAt
  have hMono : Monotone g := monotone_of_deriv_nonneg hDiff (fun s => by
    rw [(hg' s).deriv]
    exact hNonneg _)
  let U := g ⁻¹' Ioo l u
  have hU : IsOpen U := isOpen_Ioo.preimage hDiff.continuous
  have h0 : 0 ∈ U := by change f (Φ (x, 0)) ∈ Ioo l u; rwa [hZero]
  have htU : t ∈ U := by change f (Φ (x, t)) ∈ Ioo l u; rwa [ht]
  have hOrd : OrdConnected U := ordConnected_Ioo.preimage_mono hMono
  obtain ⟨s, w, hZeroI, htI, hInU⟩ := exists_open_interval_of_isOpen_ordConnected hU hOrd h0 htU
  have hInt (r : ℝ) (hr : r ∈ Ioo s w) : Φ (x, r) ∈ C.target := by
    rw [hCT]
    exact hInU hr
  have hSame := regularHeightChartLift_orbit_first_coordinate_eq
    C hC hCi V slope hLift Φ hFlow x hZeroI hInt t htI
  have hXY : (C.symm (Φ (x, t))).1 = y := by
    rw [hSame, hZero, show C.symm x = (y, a) from C.left_inv (hIn a ha)]
  have hPhiT := hInt t htI
  have hSecond : (C.symm (Φ (x, t))).2 = b := by
    rw [← hHeight (C.symm (Φ (x, t))) (C.map_target hPhiT), C.right_inv hPhiT, ht]
  exact ⟨t, (C.right_inv hPhiT).symm.trans (congrArg C (Prod.ext hXY hSecond))⟩

end

end Uniruledness.AbelianCover
