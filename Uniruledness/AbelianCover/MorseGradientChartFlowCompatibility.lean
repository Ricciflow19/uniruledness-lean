import Uniruledness.AbelianCover.MorseChartGradientField
import Uniruledness.AbelianCover.SmoothCompactSupportFlow

/-! A compactly supported gradient-like flow follows the
explicit quadratic trajectory whenever that trajectory stays
in the region where the fields agree. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {E V F M : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M] [SigmaCompactSpace M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, F) ∞ M]
  [T2Space M] [SigmaCompactSpace M] in
/-- Transport an explicit quadratic trajectory from the model
space along a chart on which the ambient field has the same form. -/
theorem isMIntegralCurveOn_quadraticMorseGradientFlow_in_chart
    (c : OpenPartialHomeomorph M (E × V))
    (hci : ContMDiffOn (Model (E × V)) (Model F) ∞ c.symm c.target)
    (W : ∀ x : M, TangentSpace (Model F) x) (z : E × V) {T : Set ℝ}
    (hT : ∀ t ∈ T, quadraticMorseGradientFlow t z ∈ c.target ∧
      W (c.symm (quadraticMorseGradientFlow t z)) =
        morseChartGradientField c (c.symm (quadraticMorseGradientFlow t z))) :
    IsMIntegralCurveOn (I := Model F) (fun t => c.symm (quadraticMorseGradientFlow t z)) W T := by
  intro t ht
  let u := quadraticMorseGradientFlow t z
  have hu := (hT t ht).1
  have hC := (hci.contMDiffAt (c.open_target.mem_nhds hu)).mdifferentiableAt (by simp)
  have hV : HasMFDerivAt R (Model (E × V)) (fun t => quadraticMorseGradientFlow t z) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (quadraticMorseGradientField u)) := by
    apply hasMFDerivAt_iff_hasFDerivAt.mpr
    have hPath : HasDerivAt (fun s => quadraticMorseGradientFlow s z) (quadraticMorseGradientField u) t :=
      hasDerivAt_quadraticMorseGradientFlow z t
    exact hPath.hasFDerivAt
  have hComp := HasMFDerivAt.comp t hC.hasMFDerivAt hV
  apply (hComp.congr_mfderiv ?_).hasMFDerivWithinAt
  change (mfderiv (Model (E × V)) (Model F) c.symm u).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (quadraticMorseGradientField u)) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (W (c.symm u))
  apply ContinuousLinearMap.ext
  intro s
  let L : (E × V) →L[ℝ] F := mfderiv (Model (E × V)) (Model F) c.symm u
  have hVal : W (c.symm u) = L (quadraticMorseGradientField u) := by
    rw [(hT t ht).2]
    change mfderiv (Model (E × V)) (Model F) c.symm (c (c.symm u)) (quadraticMorseGradientField (c (c.symm u))) =
      L (quadraticMorseGradientField u)
    rw [c.right_inv hu]
    rfl
  change L (s • quadraticMorseGradientField u) = s • W (c.symm u)
  rw [hVal, map_smul]
  rfl

set_option maxHeartbeats 5500000 in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] [SigmaCompactSpace M] in
/-- A global integral flow agrees with the explicit quadratic
trajectory on any chart interval containing time zero on which
the ambient field agrees with the prescribed chart field. -/
theorem morseGradientFlow_eq_quadratic_in_chart_interval
    (c : OpenPartialHomeomorph M (E × V))
    (hci : ContMDiffOn (Model (E × V)) (Model F) ∞ c.symm c.target)
    (W : ∀ x : M, TangentSpace (Model F) x)
    (hW : ContMDiff (Model F) ((Model F).prod (Model F)) ∞ (fun x => TotalSpace.mk' F x (W x)))
    (Φ : M × ℝ → M) (hZero : ∀ x, Φ (x, 0) = x)
    (hFlow : ∀ x, IsMIntegralCurve (I := Model F) (fun t => Φ (x, t)) W)
    {U : Set M} (hMatch : ∀ x ∈ U, W x = morseChartGradientField c x)
    (z : E × V) {a b : ℝ} (hStart : (0 : ℝ) ∈ Ioo a b)
    (hDomain : ∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ c.target ∧
      c.symm (quadraticMorseGradientFlow t z) ∈ U) :
    ∀ t ∈ Ioo a b, Φ (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z) := by
  let γ (t : ℝ) := c.symm (quadraticMorseGradientFlow t z)
  have hγ : IsMIntegralCurveOn (I := Model F) γ W (Ioo a b) :=
    isMIntegralCurveOn_quadraticMorseGradientFlow_in_chart c hci W z
      (fun t ht => ⟨(hDomain t ht).1, hMatch _ (hDomain t ht).2⟩)
  have hStart' : Φ (c.symm z, 0) = γ 0 := by simp [γ, hZero]
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hStart
    (hW.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) ((hFlow _).isMIntegralCurveOn _) hγ hStart'

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] [SigmaCompactSpace M] in
/-- The ambient flow and the quadratic model agree for a
joint neighborhood of a chart point and time zero. -/
theorem eventually_local_quadratic_morse_flow_match
    (c : OpenPartialHomeomorph M (E × V))
    (hci : ContMDiffOn (Model (E × V)) (Model F) ∞ c.symm c.target)
    (W : ∀ x : M, TangentSpace (Model F) x)
    (hW : ContMDiff (Model F) ((Model F).prod (Model F)) ∞ (fun x => TotalSpace.mk' F x (W x)))
    (Φ : M × ℝ → M) (hZero : ∀ x, Φ (x, 0) = x)
    (hFlow : ∀ x, IsMIntegralCurve (I := Model F) (fun t => Φ (x, t)) W)
    {U : Set M} (hU : IsOpen U) (hUS : U ⊆ c.source)
    (hMatch : ∀ x ∈ U, W x = morseChartGradientField c x)
    {z₀ : E × V} (hz₀ : z₀ ∈ c '' U) :
    ∀ᶠ z : (E × V) × ℝ in 𝓝 (z₀, (0 : ℝ)), z.1 ∈ c.target ∧
      quadraticMorseGradientFlow z.2 z.1 ∈ c.target ∧
      Φ (c.symm z.1, z.2) = c.symm (quadraticMorseGradientFlow z.2 z.1) := by
  let O := c '' U
  have hO : IsOpen O := c.isOpen_image_of_subset_source hU hUS
  have hOData {z : E × V} (hz : z ∈ O) : z ∈ c.target ∧ c.symm z ∈ U := by
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨c.map_source (hUS hx), (c.left_inv (hUS hx)).symm ▸ hx⟩
  let G (z : (E × V) × ℝ) := quadraticMorseGradientFlow z.2 z.1
  have hFlowC : Continuous G :=
    ((Real.continuous_exp.comp continuous_snd.neg).smul continuous_fst.fst).prodMk
      ((Real.continuous_exp.comp continuous_snd).smul continuous_fst.snd)
  have hAt : G (z₀, 0) ∈ O := by
    change quadraticMorseGradientFlow 0 z₀ ∈ O
    rw [quadraticMorseGradientFlow_zero]
    exact hz₀
  have hProdNear : G ⁻¹' O ∈ 𝓝 (z₀, (0 : ℝ)) :=
    (hO.preimage hFlowC).mem_nhds hAt
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hProdNear
  obtain ⟨a, b, hStart, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  have hNear : A ×ˢ Ioo a b ∈ 𝓝 (z₀, (0 : ℝ)) :=
    mem_nhds_prod_iff.mpr ⟨A, hA, Ioo a b, isOpen_Ioo.mem_nhds hStart, Subset.rfl⟩
  apply Filter.mem_of_superset hNear
  intro z hz
  have hAll (s : ℝ) (hs : s ∈ Ioo a b) :
      quadraticMorseGradientFlow s z.1 ∈ c.target ∧
        c.symm (quadraticMorseGradientFlow s z.1) ∈ U := by
    have hProd : (z.1, s) ∈ A ×ˢ B := ⟨hz.1, hI hs⟩
    have hIn : (z.1, s) ∈ G ⁻¹' O := @hAB (z.1, s) hProd
    change quadraticMorseGradientFlow s z.1 ∈ O at hIn
    exact hOData (z := quadraticMorseGradientFlow s z.1) hIn
  have hzAt := (hAll 0 hStart).1
  rw [quadraticMorseGradientFlow_zero] at hzAt
  exact ⟨hzAt, (hAll _ hz.2).1,
    morseGradientFlow_eq_quadratic_in_chart_interval c hci W hW Φ hZero hFlow hMatch
      z.1 hStart hAll z.2 hz.2⟩

set_option maxHeartbeats 7000000 in
/-- The global gradient-like flow of a compact isolated Morse
band has the specified quadratic trajectories on chart intervals. -/
theorem exists_compactMorseBand_gradientLikeFlow
    {f : M → ℝ} (hf : ContMDiff (Model F) R ∞ f)
    (c : OpenPartialHomeomorph M (E × V))
    (hc : ContMDiffOn (Model F) (Model (E × V)) ∞ c c.source)
    (hci : ContMDiffOn (Model (E × V)) (Model F) ∞ c.symm c.target)
    {p : M} (hp : p ∈ c.source) (h₀ : c p = 0)
    (hQ : ∀ x ∈ c.source, f x = f p + quadraticMorseFunction (c x))
    {l u : ℝ} (hP : f p ∈ Ioo l u) (hK : IsCompact (f ⁻¹' Icc l u))
    (hCrit : ∀ x, f x ∈ Icc l u → mfderiv (Model F) R f x = 0 → x = p) :
    ∃ (U : Set M) (W : ∀ x : M, TangentSpace (Model F) x) (Φ : M × ℝ → M),
      IsOpen U ∧ p ∈ U ∧ U ⊆ c.source ∧ W p = 0 ∧
      ContMDiff (Model F) ((Model F).prod (Model F)) ∞ (fun x => TotalSpace.mk' F x (W x)) ∧
      ContMDiff ((Model F).prod R) (Model F) ∞ Φ ∧
      (∀ x, Φ (x, 0) = x) ∧
      (∀ x, IsMIntegralCurve (I := Model F) (fun t => Φ (x, t)) W) ∧
      (∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t)) ∧
      (∀ x, f x ∈ Icc l u → x ≠ p → (0 : ℝ) < mfderiv (Model F) R f x (W x)) ∧
      ∀ z : E × V, ∀ {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
        (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ c.target ∧
          c.symm (quadraticMorseGradientFlow t z) ∈ U) →
        ∀ t ∈ Ioo a b, Φ (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z) := by
  obtain ⟨C, U, W, hC, hU, hpU, hUS, hOff, hW, hMatch, hpW, hPos⟩ :=
    exists_compactMorseBand_gradientLikeField hf c hc hci hp h₀ hQ hP hK hCrit
  obtain ⟨Φ, hΦ, hZero, hFlow, hAdd⟩ := exists_smooth_manifoldFlow_of_compact_support W hW hC hOff
  refine ⟨U, W, Φ, hU, hpU, hUS, hpW, hW, hΦ, hZero, hFlow, hAdd, hPos, ?_⟩
  intro z a b hStart hDomain
  exact morseGradientFlow_eq_quadratic_in_chart_interval c hci W hW Φ hZero hFlow hMatch
    z hStart hDomain

end

end Uniruledness.AbelianCover
