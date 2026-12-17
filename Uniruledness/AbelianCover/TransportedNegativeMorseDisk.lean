import Uniruledness.AbelianCover.MorseDiskChartGluing
import Uniruledness.AbelianCover.HeightTransportChartGerm
import Uniruledness.AbelianCover.MorseDiskChartGradientAlignment
import Uniruledness.AbelianCover.SmoothFlowTargetLevelTime

/-! Transport a quadratic Morse chart down a regular band
and glue it to the original chart along a small sphere in
the negative disk. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {D M E V : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev R := Model ℝ

set_option maxHeartbeats 13500000 in
set_option maxRecDepth 1300 in
/-- Extend the quadratic chart about a compact part of the
negative eigenspace if the corresponding radial trajectories
reach the required heights transversely. -/
theorem exists_transported_morse_chart_over_compact_negative_set
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞
      (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    {p : M} {B : Set E} (hB : IsCompact B) (hZeroB : (0 : E) ∈ B)
    (c : OpenPartialHomeomorph M (E × V))
    (hc : ContMDiffOn (Model D) (Model (E × V)) ∞ c c.source)
    (hci : ContMDiffOn (Model (E × V)) (Model D) ∞ c.symm c.target)
    (h₀ : c p = 0) (hHeight : ∀ y ∈ c.source, f y = f p + quadraticMorseFunction (c y))
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) (hUS : U ⊆ c.source)
    (hMatch : ∀ y ∈ U, W y = morseChartGradientField c y)
    (hReach : ∀ x ∈ B, x ≠ 0 → ∀ t : ℝ,
      let z := quadraticMorseGradientFlow t (x, (0 : V))
      ‖z.1‖ ≤ ‖x‖ → z ∈ c.target → c.symm z ∈ U →
      (c.symm z, f p - ‖x‖ ^ 2) ∈ transverseFlowHeightDomain f W Φ) :
    ∃ ρ > 0, ∃ T : OpenPartialHomeomorph (E × V) M,
      B ×ˢ closedBall (0 : V) ρ ⊆ T.source ∧
      ContMDiffOn (Model (E × V)) (Model D) ∞ T T.source ∧
      ContMDiffOn (Model D) (Model (E × V)) ∞ T.symm T.target ∧
      T 0 = p ∧ (∀ z ∈ T.source, f (T z) = quadraticMorseHeight (f p) z) ∧
      (T : E × V → M) =ᶠ[𝓝 0] c.symm ∧
      (∀ z ∈ T.source, MorseDiskChartAlignedAt T W z) ∧
      ∀ x : E, (x, (0 : V)) ∈ T.source → x ≠ 0 →
        ∃ (a : ℝ), 0 < a ∧ (a • x, (0 : V)) ∈ c.target ∧ c.symm (a • x, 0) ∈ U ∧
          ∃ t, T (x, 0) = Φ (c.symm (a • x, 0), t) := by
  let Z := E × V
  let h := quadraticMorseHeight (E := E) (V := V) (f p)
  let O := c '' U
  have hO : IsOpen O := c.isOpen_image_of_subset_source hU hUS
  have hOZero : (0 : Z) ∈ O := ⟨p, hpU, h₀⟩
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hOZero)
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hrε : r < ε := half_lt_self hε
  have hOData {z : Z} (hz : z ∈ O) : z ∈ c.target ∧ c.symm z ∈ U := by
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨c.map_source (hUS hy), (c.left_inv (hUS hy)).symm ▸ hy⟩
  have hAxisC (x : E) (hx : ‖x‖ ≤ r) : (x, (0 : V)) ∈ O := by
    apply hεO
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg x)]
    exact hx.trans_lt hrε
  let b := f p - r ^ 2
  obtain ⟨L, σ, hσ, hLTime, hLSlope, hLDomain, hLEval⟩ := exists_quadratic_morse_height_transport (E := E) (V := V) (f p)
  obtain ⟨A, τ, hτ, hATime, hADomain, hASlope, hAEval⟩ :=
    exists_smoothHeightTransport_of_flow f hf W hW Φ hΦ hZero hFlow hAdd hNonneg
  have hCh (z : Z) (hz : z ∈ c.target) : f (c.symm z) = h z := by
    rw [hHeight _ (c.map_target hz), c.right_inv hz]
    rfl
  obtain ⟨T₁, hT₁Src, _, hT₁Eq, hT₁, hTi₁, hH₁⟩ :=
    exists_chart_extended_by_height_transport L A c.symm b (contDiff_quadraticMorseHeight _).contMDiff
      hf hci hc hCh
  have hAxisH (x : E) : h (x, 0) = f p - ‖x‖ ^ 2 := by
    simp [h, quadraticMorseHeight, quadraticMorseFunction, sub_eq_add_neg]
  have hSeedPos (z : Z) (hz : z ∈ O) (hne : z ≠ 0) : 0 < A.slope (c.symm z) := by
    have hzU := hOData hz
    have hpS := hUS hpU
    have hneP : c.symm z ≠ p := by
      intro he
      apply hne
      exact (c.right_inv hzU.1).symm.trans ((congrArg c he).trans h₀)
    have hSlope := mfderiv_morseChartGradientField_pos hf c hci hpS h₀ hHeight (c.map_target hzU.1) hneP
    have he := congrFun hASlope (c.symm z)
    have hEq := congrArg (fun w : TangentSpace (Model D) (c.symm z) =>
      (mfderiv (Model D) R f (c.symm z) w : ℝ)) (hMatch _ hzU.2)
    exact lt_of_lt_of_eq hSlope (he.trans hEq).symm
  have hRadialSeed (x : E) (hx : x ≠ 0) :
      ((x, (0 : V)), b) ∈ L.domain ∧
      ∃ (t : ℝ) (z : E), ‖z‖ = r ∧ L.go ((x, 0), b) = (z, 0) ∧
        quadraticMorseGradientFlow t (x, (0 : V)) = (z, 0) := by
    obtain ⟨t, ht, hts⟩ := exists_quadratic_morse_negative_axis_height
      (E := E) (V := V) (sub_lt_self (f p) (sq_pos_of_pos hr)) hx
    have hMem : ((x, (0 : V)), b) ∈ L.domain := (hLDomain _ _).2 ⟨t, ht, hts⟩
    have hG := hLEval (x, 0) b hMem t ht
    let z := Real.exp (-t) • x
    have hZ : quadraticMorseGradientFlow t (x, (0 : V)) = (z, 0) := by
      simp [quadraticMorseGradientFlow, z]
    have he : ‖z‖ ^ 2 = r ^ 2 := by
      change h (quadraticMorseGradientFlow t (x, 0)) = b at ht
      rw [hZ, hAxisH] at ht
      dsimp only [b] at ht
      linarith
    have hz : ‖z‖ = r := by
      simpa only [Real.sqrt_sq (norm_nonneg z), Real.sqrt_sq hr.le] using congrArg Real.sqrt he
    exact ⟨hMem, t, z, hz, hG.trans hZ, hZ⟩
  have hREach (x : E) (hxB : x ∈ B) (hx : r ≤ ‖x‖) : ((x, (0 : V)) : Z) ∈ T₁.source := by
    have hx₀ : x ≠ 0 := norm_pos_iff.mp (hr.trans_le hx)
    obtain ⟨hMem, t, z, hz, he, hModel⟩ := hRadialSeed x hx₀
    have hzO : ((z, (0 : V)) : Z) ∈ O := hAxisC z hz.le
    have hzData := hOData hzO
    have hzNe : ((z, (0 : V)) : Z) ≠ 0 := fun hh =>
      (norm_pos_iff.mp (hz.symm ▸ hr)) (congrArg Prod.fst hh)
    have hNorm : ‖z‖ ≤ ‖x‖ := hz ▸ hx
    have hReached : (c.symm (z, 0), f p - ‖x‖ ^ 2) ∈ transverseFlowHeightDomain f W Φ := by
      have hRadial := hReach x hxB hx₀ t
      dsimp only at hRadial
      rw [hModel] at hRadial
      exact hRadial hNorm hzData.1 hzData.2
    rw [hT₁Src]
    change ((x, (0 : V)), b) ∈ L.domain ∧ 0 < L.slope (x, 0) ∧
      L.go ((x, 0), b) ∈ c.target ∧ 0 < A.slope (c.symm (L.go ((x, 0), b))) ∧
      (c.symm (L.go ((x, 0), b)), h (x, 0)) ∈ A.domain
    rw [he, hADomain, hAxisH]
    have hLPos : 0 < L.slope (x, (0 : V)) := by
      rw [hLSlope]
      simpa [morseTransverseRadiusSq] using mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr hx₀))
    exact ⟨hMem, hLPos, hzData.1, hSeedPos _ hzO hzNe, hReached⟩
  have hGerm (x : E) (hx : ‖x‖ = r) : (c.symm : Z → M) =ᶠ[𝓝 (x, 0)] T₁ := by
    have hx₀ : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ hr)
    have hDom := (hRadialSeed x hx₀).1
    have hτZero : σ ((x, 0), b) = 0 := by
      have hN : ((x, (0 : V)) : Z) ≠ 0 := fun h => hx₀ (congrArg Prod.fst h)
      apply (strictMono_height_quadraticMorseGradientFlow hN).injective
      have hh := L.height_go _ hDom
      rw [hLTime] at hh
      have hRight : h (x, 0) = b := by rw [hAxisH, hx]
      have he : h (quadraticMorseGradientFlow (σ ((x, 0), b)) (x, 0)) = h (x, 0) :=
        hh.trans hRight.symm
      change quadraticMorseFunction (quadraticMorseGradientFlow (σ ((x, 0), b)) (x, 0)) =
        quadraticMorseFunction (quadraticMorseGradientFlow 0 (x, 0))
      rw [quadraticMorseGradientFlow_zero]
      unfold h quadraticMorseHeight at he
      linarith
    have hLPos : 0 < L.slope (x, (0 : V)) := by
      rw [hLSlope]
      simpa [morseTransverseRadiusSq, hx] using mul_pos two_pos (sq_pos_of_pos hr)
    have hAPos : 0 < A.slope (c.symm (x, 0)) :=
      hSeedPos _ (hAxisC x hx.le) (fun hn => hx₀ (congrArg Prod.fst hn))
    have hReach (y : M) (t : ℝ) (ht : 0 < A.slope (Φ (y, t))) :
        (y, f (Φ (y, t))) ∈ A.domain := by
      rw [hADomain]
      rw [hASlope] at ht
      exact ⟨t, rfl, ht⟩
    have he := eventually_height_chart_transport_eq_of_local_flow_match L A c.symm b
      (hOData (hAxisC x hx.le)).1 hCh
      (fun z => quadraticMorseGradientFlow z.2 z.1) Φ σ hσ.continuousOn hLTime
      hDom hτZero hLPos hAPos quadraticMorseGradientFlow_zero hZero hAdd hReach hAEval
      (eventually_local_quadratic_morse_flow_match c hci W hW Φ hZero hFlow hU hUS hMatch
        (hAxisC x hx.le))
    rw [hT₁Eq]
    exact he.mono (fun _ ht => ht.2.symm)
  let T₀ := c.symm.restrOpen O hO
  have hT₀ : ContMDiffOn (Model Z) (Model D) ∞ T₀ T₀.source := hci.mono inter_subset_left
  have hTi₀ : ContMDiffOn (Model D) (Model Z) ∞ T₀.symm T₀.target :=
    hc.mono inter_subset_left
  have hA₀ (z : Z) (hz : z ∈ T₀.source) : MorseDiskChartAlignedAt T₀ W z := by
    have ht : Tendsto (fun t : ℝ => (z, t)) (𝓝 0) (𝓝 (z, (0 : ℝ))) :=
      continuousAt_const.prodMk continuousAt_id
    have he := ht.eventually
      (eventually_local_quadratic_morse_flow_match c hci W hW Φ hZero hFlow hU hUS hMatch hz.2)
    have hOrb : (fun t => T₀ (quadraticMorseGradientFlow t z)) =ᶠ[𝓝 0]
        ((fun t => Φ (T₀ z, t)) ∘ id) := he.mono (fun _ hu => hu.2.2.symm)
    exact morseDiskChartAlignedAt_of_orbit_germ T₀ z
      (hT₀.contMDiffAt (T₀.open_source.mem_nhds hz)) W (hFlow (T₀ z))
      one_pos (hasDerivAt_id 0) (hZero (T₀ z)) hOrb
  have hA₁ (z : Z) (hz : z ∈ T₁.source) : MorseDiskChartAlignedAt T₁ W z := by
    let Ψ (u : Z × ℝ) := quadraticMorseGradientFlow u.2 u.1
    have hΨ : Continuous Ψ :=
      ((Real.continuous_exp.comp continuous_snd.neg).smul continuous_fst.fst).prodMk
        ((Real.continuous_exp.comp continuous_snd).smul continuous_fst.snd)
    have hDom : z ∈ heightChartTransportDomain L A c.symm b := hT₁Src ▸ hz
    let d : ℝ := L.slope z
    have hD : HasDerivAt (fun t => h (Ψ (z, t))) d 0 := by
      have hZ : HasDerivAt (fun t => Ψ (z, t)) (quadraticMorseGradientField z) 0 := by
        simpa only [Ψ, quadraticMorseGradientFlow_zero] using hasDerivAt_quadraticMorseGradientFlow z 0
      have hDiff : DifferentiableAt ℝ h z :=
        (contDiff_quadraticMorseHeight (f p)).differentiable (by simp) z
      have hComp := hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hZ (quadraticMorseGradientFlow_zero z).symm
      have he : fderiv ℝ h z (quadraticMorseGradientField z) = d := by
        change fderiv ℝ (quadraticMorseHeight (f p)) z (quadraticMorseGradientField z) = L.slope z
        rw [hLSlope, fderiv_quadraticMorseHeight_gradientField]
      exact he ▸ hComp
    obtain ⟨s, hs, hS, hEq, hG⟩ := exists_positive_time_change_for_transported_height_chart
      hf L A c.symm T₁ b hT₁Src hT₁Eq Ψ Φ τ hΨ quadraticMorseGradientFlow_zero
      (fun x s t => quadraticMorseGradientFlow_add s t x)
      (fun u _ => ⟨σ u, hLTime u⟩)
      (fun u hu t ht => hLEval u.1 u.2 hu t ht)
      hATime hτ W hFlow hASlope hz hDom.2.1 hD
    exact morseDiskChartAlignedAt_of_orbit_germ T₁ z
      (hT₁.contMDiffAt (T₁.open_source.mem_nhds hz)) W (hFlow _) hs hS hEq hG
  obtain ⟨ρ, hρ, T, hDom, hT, hTi, hTH, hNear, hPatch⟩ :=
    exists_glued_quadratic_morse_chart_over_compact_negative_set f (f p) hr hB hZeroB
      T₀ T₁ hT₀ hTi₀ hT₁ hTi₁
      (fun z hz => hCh z hz.1) hH₁
      (fun x hx => ⟨(hOData (hAxisC x hx)).1, hAxisC x hx⟩) hREach hGerm
  refine ⟨ρ, hρ, T, hDom, hT, hTi, hNear.eq_of_nhds.trans ?_, hTH, hNear, ?_, ?_⟩
  · change c.symm 0 = p
    rw [← h₀, c.left_inv (hUS hpU)]
  · intro z hz
    rcases hPatch z hz with ⟨hz₀, hG₀⟩ | ⟨hz₁, hG₁⟩
    · exact (hA₀ z hz₀).congr hG₀
    · exact (hA₁ z hz₁).congr hG₁
  · intro x hx hx₀
    rcases hPatch (x, (0 : V)) hx with ⟨hX, hG₀⟩ | ⟨hX, hG₁⟩
    · have hO' : (x, (0 : V)) ∈ O := hX.2
      have hEq : T (x, (0 : V)) = c.symm (x, 0) := hG₀.eq_of_nhds
      have hSeed := hOData hO'
      exact ⟨1, zero_lt_one, by simpa using hSeed.1, by simpa using hSeed.2,
        0, by simpa only [one_smul, hZero] using hEq⟩
    · obtain ⟨_, t, v, hv, hGo, hV⟩ := hRadialSeed x hx₀
      let a := Real.exp (-t)
      have ha : 0 < a := Real.exp_pos _
      have hV' : v = a • x := (congrArg Prod.fst hV).symm
      have hSeed := hOData (hAxisC v hv.le)
      have hGo' : T₁ (x, (0 : V)) = A.go (c.symm (a • x, 0), h (x, 0)) := by
        rw [congrFun hT₁Eq]
        change A.go (c.symm (L.go ((x, 0), b)), h (x, 0)) = _
        rw [hGo, hV']
      refine ⟨a, ha, hV' ▸ hSeed.1, hV' ▸ hSeed.2, τ (c.symm (a • x, 0), h (x, 0)), ?_⟩
      exact hG₁.eq_of_nhds.trans (hGo'.trans (hATime _))

set_option maxHeartbeats 13500000 in
set_option maxRecDepth 1300 in
/-- In a proper regular band below the Morse point, its
negative disk extends to a larger quadratic chart down to
any height strictly inside the band. -/
theorem exists_transported_quadratic_negative_morse_disk_in_compact_band
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞
      (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    {p : M} {d k : ℝ} (hCompact : IsCompact (f ⁻¹' Icc d (f p)))
    (hdk : d < k) (hkp : k < f p)
    (hPos : ∀ y, f y ∈ Ioo d (f p) → (0 : ℝ) < mfderiv (Model D) R f y (W y))
    (c : OpenPartialHomeomorph M (E × V))
    (hc : ContMDiffOn (Model D) (Model (E × V)) ∞ c c.source)
    (hci : ContMDiffOn (Model (E × V)) (Model D) ∞ c.symm c.target)
    (h₀ : c p = 0) (hHeight : ∀ y ∈ c.source, f y = f p + quadraticMorseFunction (c y))
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) (hUS : U ⊆ c.source)
    (hMatch : ∀ y ∈ U, W y = morseChartGradientField c y) :
    ∃ ρ > 0, ∃ T : OpenPartialHomeomorph (E × V) M,
      closedBall (0 : E) (Real.sqrt (f p - k)) ×ˢ closedBall (0 : V) ρ ⊆ T.source ∧
      ContMDiffOn (Model (E × V)) (Model D) ∞ T T.source ∧
      ContMDiffOn (Model D) (Model (E × V)) ∞ T.symm T.target ∧
      T 0 = p ∧ (∀ z ∈ T.source, f (T z) = quadraticMorseHeight (f p) z) ∧
      (T : E × V → M) =ᶠ[𝓝 0] c.symm ∧
      (∀ z ∈ T.source, MorseDiskChartAlignedAt T W z) ∧
      ∀ x : E, (x, (0 : V)) ∈ T.source → x ≠ 0 →
        ∃ (a : ℝ), 0 < a ∧ (a • x, (0 : V)) ∈ c.target ∧ c.symm (a • x, 0) ∈ U ∧
          ∃ t, T (x, 0) = Φ (c.symm (a • x, 0), t) := by
  let R₀ := Real.sqrt (f p - k)
  have hR₀ : 0 < R₀ := Real.sqrt_pos.mpr (sub_pos.mpr hkp)
  have hR₀Sq : R₀ ^ 2 = f p - k := Real.sq_sqrt (sub_nonneg.mpr hkp.le)
  have hReach : ∀ x ∈ closedBall (0 : E) R₀, x ≠ 0 → ∀ t : ℝ,
      let z := quadraticMorseGradientFlow t (x, (0 : V))
      ‖z.1‖ ≤ ‖x‖ → z ∈ c.target → c.symm z ∈ U →
      (c.symm z, f p - ‖x‖ ^ 2) ∈ transverseFlowHeightDomain f W Φ := by
    intro x hx hx₀ t z hNorm hz _
    have hZ : z.2 = 0 := by simp [z, quadraticMorseGradientFlow]
    have hz₀ : z.1 ≠ 0 := smul_ne_zero (Real.exp_ne_zero (-t)) hx₀
    let y := c.symm z
    let b := f p - ‖x‖ ^ 2
    have hY : f y = f p - ‖z.1‖ ^ 2 := by
      rw [hHeight _ (c.map_target hz), c.right_inv hz]
      simp [quadraticMorseFunction, hZ, sub_eq_add_neg]
    have hB : k ≤ b := by
      have hSq := pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp hx) 2
      rw [hR₀Sq] at hSq
      change k ≤ f p - ‖x‖ ^ 2
      linarith
    have hYb : b ≤ f y := by
      rw [hY]
      exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg z.1) hNorm 2) _
    have hYp : f y < f p := by rw [hY]; exact sub_lt_self _ (sq_pos_of_pos (norm_pos_iff.mpr hz₀))
    let lo := (d + k) / 2
    let hi := (f y + f p) / 2
    have hDLo : d < lo := by dsimp [lo]; linarith
    have hLoK : lo < k := by dsimp [lo]; linarith
    have hYHi : f y < hi := by dsimp [hi]; linarith
    have hHiP : hi < f p := by dsimp [hi]; linarith
    have hBandPos (u : M) (hu : f u ∈ Icc lo hi) : (0 : ℝ) < mfderiv (Model D) R f u (W u) :=
      hPos u ⟨hDLo.trans_le hu.1, hu.2.trans_lt hHiP⟩
    have hLocalCompact : IsCompact (f ⁻¹' Icc lo hi) :=
      hCompact.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
        (preimage_mono (Icc_subset_Icc hDLo.le hHiP.le))
    obtain ⟨τ, _, hTime⟩ :=
      exists_smooth_flow_targetLevel_time f hf W hW Φ hΦ hZero hFlow hNonneg hLocalCompact hBandPos
    have hSeed : f y ∈ Ioo lo hi := ⟨hLoK.trans_le (hB.trans hYb), hYHi⟩
    have hTarget : b ∈ Ioo lo hi := ⟨hLoK.trans_le hB, hYb.trans_lt hYHi⟩
    have hHit := (hTime y b hSeed hTarget).1
    exact ⟨τ (y, b), hHit, hBandPos _ (hHit.symm ▸ Ioo_subset_Icc_self hTarget)⟩
  obtain ⟨ρ, hρ, T, hDom, hT, hTi, hP, hHeightT, hGerm, hAligned, hRay⟩ :=
    exists_transported_morse_chart_over_compact_negative_set f hf W hW Φ hΦ hZero hFlow hAdd
      hNonneg (isCompact_closedBall (0 : E) R₀) (mem_closedBall_self hR₀.le) c hc hci h₀ hHeight
      hU hpU hUS hMatch hReach
  exact ⟨ρ, hρ, T, hDom, hT, hTi, hP, hHeightT, hGerm, hAligned, hRay⟩

set_option maxHeartbeats 13500000 in
set_option maxRecDepth 1300 in
/-- In a proper regular band below the Morse point, its
negative disk extends to a larger quadratic chart down to
any height strictly inside the band. -/
theorem exists_transported_quadratic_negative_morse_disk
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞
      (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    {p : M} {d k : ℝ} (hdk : d < k) (hkp : k < f p)
    (hPos : ∀ y, f y ∈ Ioo d (f p) → (0 : ℝ) < mfderiv (Model D) R f y (W y))
    (c : OpenPartialHomeomorph M (E × V))
    (hc : ContMDiffOn (Model D) (Model (E × V)) ∞ c c.source)
    (hci : ContMDiffOn (Model (E × V)) (Model D) ∞ c.symm c.target)
    (h₀ : c p = 0) (hHeight : ∀ y ∈ c.source, f y = f p + quadraticMorseFunction (c y))
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) (hUS : U ⊆ c.source)
    (hMatch : ∀ y ∈ U, W y = morseChartGradientField c y) :
    ∃ ρ > 0, ∃ T : OpenPartialHomeomorph (E × V) M,
      closedBall (0 : E) (Real.sqrt (f p - k)) ×ˢ closedBall (0 : V) ρ ⊆ T.source ∧
      ContMDiffOn (Model (E × V)) (Model D) ∞ T T.source ∧
      ContMDiffOn (Model D) (Model (E × V)) ∞ T.symm T.target ∧
      T 0 = p ∧ (∀ z ∈ T.source, f (T z) = quadraticMorseHeight (f p) z) ∧
      (T : E × V → M) =ᶠ[𝓝 0] c.symm ∧
      ∀ z ∈ T.source, MorseDiskChartAlignedAt T W z := by
  obtain ⟨ρ, hρ, T, hDom, hT, hTi, hP, hHeightT, hGerm, hAligned, _⟩ :=
    exists_transported_quadratic_negative_morse_disk_in_compact_band f hf W hW Φ hΦ hZero hFlow hAdd hNonneg
      (hCompact d (f p)) hdk hkp hPos c hc hci h₀ hHeight hU hpU hUS hMatch
  exact ⟨ρ, hρ, T, hDom, hT, hTi, hP, hHeightT, hGerm, hAligned⟩

end

end Uniruledness.AbelianCover
