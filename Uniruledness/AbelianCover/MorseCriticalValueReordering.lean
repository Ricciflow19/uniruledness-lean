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
/-- In the absence of a connecting orbit, lower the upper
critical value past the lower critical point while retaining
both critical points, the original flow direction, the
Morse germs up to constants, and the other critical values. -/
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
  obtain ⟨r, hr, hSeed, hSector⟩ := exists_transported_negative_morse_sectors_below_critical_height
    f hf W hW Φ hΦ hZero hFlow hAdd hNonneg hCompact (hda.trans hap) hpq hFixed hSlope
    c hc hci h₀ hHeight hU hqU hUS hMatch
  let k := (d + a) / 2
  have hdk : d < k := by dsimp [k]; linarith
  have hka : k < a := by dsimp [k]; linarith
  obtain ⟨ρ, hρ, T, hDom, hT, hTi, hT₀, hTH, _, hAligned⟩ :=
    hSector (sphere (0 : E) 1) (isCompact_sphere _ _) Subset.rfl
      (fun v hv => hNo _ (hSeed v hv).2) k ⟨hdk, hka.trans hap⟩
  have hDisk : closedBall (0 : E) (Real.sqrt (f q - k)) ×ˢ closedBall (0 : V) ρ ⊆ T.source := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    apply hDom
    refine ⟨?_, hy⟩
    by_cases h : x = 0
    · exact Or.inl (h.symm ▸ mem_closedBall_self hr.le)
    · exact Or.inr (mem_full_morseRadialSector_of_ne_zero h (mem_closedBall_zero_iff.mp hx))
  obtain ⟨g, hg, hVal, hBelow, ⟨K, hK, hOff, hKHeight, hKCrit, _⟩, hCompactG, hCrit, hGerm, hScale⟩ :=
    exists_lower_morse_critical_value_in_aligned_disk_chart f hf W hCompact q hka (hap.trans hpq)
      hρ T hT hTi hT₀ hTH hDisk hAligned
  have hKLower : K ⊆ f ⁻¹' Ioi d := fun _ hy => hdk.trans_le (hKHeight hy)
  refine ⟨g, hg, hVal, hBelow, ⟨K, hKLower, hK, hOff⟩, hCompactG, hCrit,
    fun y hy => ⟨hGerm y hy, fun hne => ?_⟩, hScale⟩
  have hyOff : y ∈ Kᶜ := fun h => hne (hKCrit y h hy)
  exact (hK.isClosed.isOpen_compl.eventually_mem hyOff).mono hOff

end

end Uniruledness.AbelianCover
