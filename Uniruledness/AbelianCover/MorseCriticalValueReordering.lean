import Uniruledness.AbelianCover.TransportedNegativeMorseSectors
import Uniruledness.AbelianCover.MorseCriticalValueLoweringThroughRegularBand

/-! An upper critical point whose descending trajectories
avoid the lower point can be moved past it in height. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {D M E V : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

omit [FiniteDimensional ℝ E] in
/-- Apart from the origin, the full radial sector of unit
directions contains every point in the corresponding disk. -/
theorem mem_full_morseRadialSector_of_ne_zero {x : E} (hx : x ≠ 0) {a : ℝ}
    (ha : ‖x‖ ≤ a) : x ∈ morseRadialSector (sphere (0 : E) 1) a := by
  let v := ‖x‖⁻¹ • x
  have hn := norm_pos_iff.mpr hx
  have hV : v ∈ sphere (0 : E) 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  refine ⟨(‖x‖, v), ⟨⟨norm_nonneg _, ha⟩, hV⟩, ?_⟩
  change ‖x‖ • v = x
  rw [show v = ‖x‖⁻¹ • x from rfl, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

set_option maxHeartbeats 7000000 in
/-- In the absence of a connecting orbit, lower the upper critical
value to or below the other value. The flow and the original Morse
germs are retained up to a positive slope factor and height shifts. -/
theorem exists_lower_morse_critical_value_of_no_connecting_orbit_in_height_window
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞ (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    {p q : M} {d a : ℝ} (hda : d < a) (hap : a ≤ f p) (hpq : f p < f q)
    {upper : ℝ} (hUpper : f q < upper)
    (hFixed : ∀ t, Φ (p, t) = p)
    (hSlope : ∀ y, f y ∈ Icc d (f q) → y ≠ p → y ≠ q →
      (0 : ℝ) < mfderiv (Model D) R f y (W y))
    (hNo : ∀ y, Tendsto (fun t => Φ (y, t)) atTop (𝓝 q) →
      ¬ Tendsto (fun t => Φ (y, t)) atBot (𝓝 p))
    (c : OpenPartialHomeomorph M (E × V))
    (hc : ContMDiffOn (Model D) (Model (E × V)) ∞ c c.source)
    (hci : ContMDiffOn (Model (E × V)) (Model D) ∞ c.symm c.target)
    (h₀ : c q = 0) (hHeight : ∀ y ∈ c.source, f y = f q + quadraticMorseFunction (c y))
    {U : Set M} (hU : IsOpen U) (hqU : q ∈ U) (hUS : U ⊆ c.source)
    (hMatch : ∀ y ∈ U, W y = morseChartGradientField c y) :
    ∃ g : M → ℝ, ContMDiff (Model D) R ∞ g ∧ g q = a ∧ (∀ y, g y ≤ f y) ∧
      (∃ K : Set M, IsCompact K ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo d upper) ∧
        MapsTo g K (Ioo d upper)) ∧
      (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧
      {y | mfderiv (Model D) R g y = 0} = {y | mfderiv (Model D) R f y = 0} ∧
      (∀ y, mfderiv (Model D) R f y = 0 →
        (∃ b : ℝ, g =ᶠ[𝓝 y] fun x => f x + b) ∧ (y ≠ q → g =ᶠ[𝓝 y] f)) ∧
      ∀ y, ∃ s : ℝ, 0 < s ∧
        let dg : ℝ := mfderiv (Model D) R g y (W y)
        let df : ℝ := mfderiv (Model D) R f y (W y)
        dg = s * df := by
  obtain ⟨r, hr, _, hSeed, hSector⟩ := exists_transported_negative_morse_sectors_below_critical_height
    f hf W hW Φ hΦ hZero hFlow hAdd hNonneg (hCompact d (f q)) (hda.trans_le hap) hpq hFixed hSlope
    c hc hci h₀ hHeight hU hqU hUS hMatch
  let k := (d + a) / 2
  have hdk : d < k := by dsimp [k]; linarith
  have hka : k < a := by dsimp [k]; linarith
  obtain ⟨ρ, hρ, T, hDom, hT, hTi, hT₀, hTH, _, hAligned, _⟩ :=
    hSector (sphere (0 : E) 1) (isCompact_sphere _ _) Subset.rfl
      (fun v hv => hNo _ (hSeed v hv).2.1) k ⟨hdk, hka.trans_le hap⟩
  let ρ' := min ρ (Real.sqrt (upper - f q) / 2)
  have hρ' : 0 < ρ' := lt_min hρ (half_pos (Real.sqrt_pos.2 (sub_pos.mpr hUpper)))
  have hρUpper : ρ' ^ 2 < upper - f q := by
    have h := min_le_right ρ (Real.sqrt (upper - f q) / 2)
    have hPos := Real.sqrt_pos.2 (sub_pos.mpr hUpper)
    have hlt : ρ' < Real.sqrt (upper - f q) := h.trans_lt (half_lt_self hPos)
    exact (sq_lt_sq₀ hρ'.le (Real.sqrt_nonneg _)).mpr hlt |>.trans_eq
      (Real.sq_sqrt (sub_nonneg.mpr hUpper.le))
  have hDisk : closedBall (0 : E) (Real.sqrt (f q - k)) ×ˢ closedBall (0 : V) ρ' ⊆ T.source := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    apply hDom
    refine ⟨?_, closedBall_subset_closedBall (min_le_left _ _) hy⟩
    by_cases h : x = 0
    · exact Or.inl (h.symm ▸ mem_closedBall_self hr.le)
    · exact Or.inr (mem_full_morseRadialSector_of_ne_zero h (mem_closedBall_zero_iff.mp hx))
  obtain ⟨g, hg, hVal, hBelow, ⟨K, hK, hOff, hBound, hKCrit, _⟩, hCompactG, hCrit, hGerm, hScale⟩ :=
    exists_lower_morse_critical_value_in_aligned_disk_chart_with_band_control f hf W hCompact q
      hka (hap.trans_lt hpq) hρ' T hT hTi hT₀ hTH hDisk hAligned
  have hF (y : M) (hy : y ∈ K) : f y ∈ Ioo d upper :=
    ⟨hdk.trans_le ((hBound y hy).1.trans (hBelow y)),
      (hBound y hy).2.trans_lt (by linarith)⟩
  have hG (y : M) (hy : y ∈ K) : g y ∈ Ioo d upper :=
    ⟨hdk.trans_le (hBound y hy).1, (hBelow y).trans_lt (hF y hy).2⟩
  refine ⟨g, hg, hVal, hBelow, ⟨K, hK, hOff, hF, hG⟩, hCompactG, hCrit,
    fun y hy => ⟨hGerm y hy, fun hne => ?_⟩, hScale⟩
  have hyOff : y ∈ Kᶜ := fun h => hne (hKCrit y h hy)
  exact (hK.isClosed.isOpen_compl.eventually_mem hyOff).mono hOff

/-- Lower an upper critical value strictly below another whose
ascending trajectories are disjoint from its descending trajectories. -/
theorem exists_reorder_morse_critical_values_of_no_connecting_orbit_in_height_window
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞ (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    {p q : M} {d a : ℝ} (hda : d < a) (hap : a < f p) (hpq : f p < f q)
    {upper : ℝ} (hUpper : f q < upper)
    (hFixed : ∀ t, Φ (p, t) = p)
    (hSlope : ∀ y, f y ∈ Icc d (f q) → y ≠ p → y ≠ q →
      (0 : ℝ) < mfderiv (Model D) R f y (W y))
    (hNo : ∀ y, Tendsto (fun t => Φ (y, t)) atTop (𝓝 q) →
      ¬ Tendsto (fun t => Φ (y, t)) atBot (𝓝 p))
    (c : OpenPartialHomeomorph M (E × V))
    (hc : ContMDiffOn (Model D) (Model (E × V)) ∞ c c.source)
    (hci : ContMDiffOn (Model (E × V)) (Model D) ∞ c.symm c.target)
    (h₀ : c q = 0) (hHeight : ∀ y ∈ c.source, f y = f q + quadraticMorseFunction (c y))
    {U : Set M} (hU : IsOpen U) (hqU : q ∈ U) (hUS : U ⊆ c.source)
    (hMatch : ∀ y ∈ U, W y = morseChartGradientField c y) :
    ∃ g : M → ℝ, ContMDiff (Model D) R ∞ g ∧ g q = a ∧ (∀ y, g y ≤ f y) ∧
      (∃ K : Set M, IsCompact K ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo d upper) ∧
        MapsTo g K (Ioo d upper)) ∧
      (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧
      {y | mfderiv (Model D) R g y = 0} = {y | mfderiv (Model D) R f y = 0} ∧
      (∀ y, mfderiv (Model D) R f y = 0 →
        (∃ b : ℝ, g =ᶠ[𝓝 y] fun x => f x + b) ∧ (y ≠ q → g =ᶠ[𝓝 y] f)) ∧
      ∀ y, ∃ s : ℝ, 0 < s ∧
        let dg : ℝ := mfderiv (Model D) R g y (W y)
        let df : ℝ := mfderiv (Model D) R f y (W y)
        dg = s * df := by
  exact exists_lower_morse_critical_value_of_no_connecting_orbit_in_height_window f hf W hW Φ hΦ
    hZero hFlow hAdd hNonneg hCompact hda hap.le hpq hUpper hFixed hSlope hNo c hc hci
    h₀ hHeight hU hqU hUS hMatch

set_option maxHeartbeats 7000000 in
/-- Lower the upper critical value as far as the prescribed height,
allowing it to coincide with the other critical value. -/
theorem exists_lower_morse_critical_value_of_no_connecting_orbit
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞ (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    {p q : M} {d a : ℝ} (hda : d < a) (hap : a ≤ f p) (hpq : f p < f q)
    (hFixed : ∀ t, Φ (p, t) = p)
    (hSlope : ∀ y, f y ∈ Icc d (f q) → y ≠ p → y ≠ q →
      (0 : ℝ) < mfderiv (Model D) R f y (W y))
    (hNo : ∀ y, Tendsto (fun t => Φ (y, t)) atTop (𝓝 q) →
      ¬ Tendsto (fun t => Φ (y, t)) atBot (𝓝 p))
    (c : OpenPartialHomeomorph M (E × V))
    (hc : ContMDiffOn (Model D) (Model (E × V)) ∞ c c.source)
    (hci : ContMDiffOn (Model (E × V)) (Model D) ∞ c.symm c.target)
    (h₀ : c q = 0) (hHeight : ∀ y ∈ c.source, f y = f q + quadraticMorseFunction (c y))
    {U : Set M} (hU : IsOpen U) (hqU : q ∈ U) (hUS : U ⊆ c.source)
    (hMatch : ∀ y ∈ U, W y = morseChartGradientField c y) :
    ∃ g : M → ℝ, ContMDiff (Model D) R ∞ g ∧ g q = a ∧ (∀ y, g y ≤ f y) ∧
      (∃ K ⊆ f ⁻¹' Ioi d, IsCompact K ∧ EqOn g f Kᶜ) ∧
      (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧
      {y | mfderiv (Model D) R g y = 0} = {y | mfderiv (Model D) R f y = 0} ∧
      (∀ y, mfderiv (Model D) R f y = 0 →
        (∃ b : ℝ, g =ᶠ[𝓝 y] fun x => f x + b) ∧ (y ≠ q → g =ᶠ[𝓝 y] f)) ∧
      ∀ y, ∃ s : ℝ, 0 < s ∧
        let dg : ℝ := mfderiv (Model D) R g y (W y)
        let df : ℝ := mfderiv (Model D) R f y (W y)
        dg = s * df := by
  obtain ⟨g, hg, hValue, hBelow, ⟨K, hK, hEq, hWin, _⟩, hCompactG, hCrit, hGerm, hScale⟩ :=
    exists_lower_morse_critical_value_of_no_connecting_orbit_in_height_window f hf W hW Φ hΦ
      hZero hFlow hAdd hNonneg hCompact hda hap hpq (lt_add_of_pos_right _ zero_lt_one)
      hFixed hSlope hNo c hc hci h₀ hHeight hU hqU hUS hMatch
  exact ⟨g, hg, hValue, hBelow, ⟨K, fun y hy => (hWin hy).1, hK, hEq⟩, hCompactG, hCrit, hGerm, hScale⟩

/-- Lower an upper critical value strictly below another whose
ascending trajectories are disjoint from its descending trajectories. -/
theorem exists_reorder_morse_critical_values_of_no_connecting_orbit
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞ (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    {p q : M} {d a : ℝ} (hda : d < a) (hap : a < f p) (hpq : f p < f q)
    (hFixed : ∀ t, Φ (p, t) = p)
    (hSlope : ∀ y, f y ∈ Icc d (f q) → y ≠ p → y ≠ q →
      (0 : ℝ) < mfderiv (Model D) R f y (W y))
    (hNo : ∀ y, Tendsto (fun t => Φ (y, t)) atTop (𝓝 q) →
      ¬ Tendsto (fun t => Φ (y, t)) atBot (𝓝 p))
    (c : OpenPartialHomeomorph M (E × V))
    (hc : ContMDiffOn (Model D) (Model (E × V)) ∞ c c.source)
    (hci : ContMDiffOn (Model (E × V)) (Model D) ∞ c.symm c.target)
    (h₀ : c q = 0) (hHeight : ∀ y ∈ c.source, f y = f q + quadraticMorseFunction (c y))
    {U : Set M} (hU : IsOpen U) (hqU : q ∈ U) (hUS : U ⊆ c.source)
    (hMatch : ∀ y ∈ U, W y = morseChartGradientField c y) :
    ∃ g : M → ℝ, ContMDiff (Model D) R ∞ g ∧ g q = a ∧ (∀ y, g y ≤ f y) ∧
      (∃ K ⊆ f ⁻¹' Ioi d, IsCompact K ∧ EqOn g f Kᶜ) ∧
      (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧
      {y | mfderiv (Model D) R g y = 0} = {y | mfderiv (Model D) R f y = 0} ∧
      (∀ y, mfderiv (Model D) R f y = 0 →
        (∃ b : ℝ, g =ᶠ[𝓝 y] fun x => f x + b) ∧ (y ≠ q → g =ᶠ[𝓝 y] f)) ∧
      ∀ y, ∃ s : ℝ, 0 < s ∧
        let dg : ℝ := mfderiv (Model D) R g y (W y)
        let df : ℝ := mfderiv (Model D) R f y (W y)
        dg = s * df := by
  exact exists_lower_morse_critical_value_of_no_connecting_orbit f hf W hW Φ hΦ hZero hFlow hAdd
    hNonneg hCompact hda hap.le hpq hFixed hSlope hNo c hc hci h₀ hHeight hU hqU hUS hMatch

end

end Uniruledness.AbelianCover
