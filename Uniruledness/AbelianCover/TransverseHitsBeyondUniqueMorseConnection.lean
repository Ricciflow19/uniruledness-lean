import Uniruledness.AbelianCover.UniformGradientEscape
import Uniruledness.AbelianCover.SmoothTransverseFlowHeight
import Uniruledness.AbelianCover.AdjacentMorseCriticalValueBand
import Uniruledness.AbelianCover.TransverseHeightTransportOfCompactSheet

/-! Compact pieces of the connecting sheets away from the
unique intersection cross common regular heights beyond the
opposite critical endpoints. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {D M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)
private abbrev R := Model ℝ

set_option maxHeartbeats 4700000 in
/-- On compact portions of the two gradient sheets away
from the unique connection, choose common transverse
target heights beyond the opposite critical values. -/
theorem exists_transverse_hits_beyond_unique_morse_connection
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    {x p q : M} (hx : f x ∈ Ioo (f p) (f q))
    (hUnique : ∀ z, f z = f x → Tendsto (fun t => Φ (z, t)) atBot (𝓝 p) →
      Tendsto (fun t => Φ (z, t)) atTop (𝓝 q) → z = x)
    (hFinite : {z | mfderiv (Model D) R f z = 0}.Finite)
    (hOnly : ∀ z, mfderiv (Model D) R f z = 0 → f z ∈ Icc (f p) (f q) → z = p ∨ z = q)
    (hWide : ∃ ε > 0, ∀ z, f z ∈ Icc (f p - ε) (f q + ε) →
      mfderiv (Model D) R f z ≠ 0 → (0 : ℝ) < mfderiv (Model D) R f z (W z))
    {K₀ K₁ : Set M} (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁)
    (hSheet₀ : ∀ z ∈ K₀, f z = f x ∧ z ≠ x ∧ Tendsto (fun t => Φ (z, t)) atBot (𝓝 p))
    (hSheet₁ : ∀ z ∈ K₁, f z = f x ∧ z ≠ x ∧ Tendsto (fun t => Φ (z, t)) atTop (𝓝 q)) :
    ∃ a < f p, ∃ b > f q,
      (∀ z ∈ K₀, (z, b) ∈ transverseFlowHeightDomain f W Φ) ∧
      ∀ z ∈ K₁, (z, a) ∈ transverseFlowHeightDomain f W Φ := by
  have hpq := hx.1.trans hx.2
  obtain ⟨ε, hε, hBand⟩ := hWide
  obtain ⟨η, hη, hCritical⟩ := exists_wider_band_with_two_critical_points f hFinite hpq
    (fun z hz hZ => hOnly z hz hZ) hε
  have hSub : Icc (f p - η) (f q + η) ⊆ Icc (f p - ε) (f q + ε) :=
    Icc_subset_Icc (sub_le_sub_left hη.2 _) (by linarith [hη.2])
  have hIn (r : ℝ) (hr : r ∈ Icc (f p) (f q)) : r ∈ Icc (f p - η) (f q + η) :=
    ⟨(sub_le_self _ hη.1.le).trans hr.1, hr.2.trans (le_add_of_nonneg_right hη.1.le)⟩
  have hSlope (z : M) (hz : f z ∈ Icc (f p - η) (f q + η)) (hp : z ≠ p) (hq : z ≠ q) :
      (0 : ℝ) < mfderiv (Model D) R f z (W z) :=
    hBand z (hSub hz) (fun he => (hCritical z he hz).elim hp hq)
  have hPos (z : M) (hz : f z ∈ Ioo (f p) (f q)) :
      (0 : ℝ) < mfderiv (Model D) R f z (W z) :=
    hSlope z (hIn _ (Ioo_subset_Icc_self hz))
      (fun he => hz.1.ne (congrArg f he).symm) (fun he => hz.2.ne (congrArg f he))
  have hUpper (z : M) (hz : f z ∈ Ioc (f p) (f q))
      (h : mfderiv (Model D) R f z (W z) = 0) : z = q := by
    by_contra he
    exact (hSlope z (hIn _ ⟨hz.1.le, hz.2⟩)
      (fun hzP => hz.1.ne (congrArg f hzP).symm) he).ne' h
  have hLower (z : M) (hz : f z ∈ Ico (f p) (f q))
      (h : mfderiv (Model D) R f z (W z) = 0) : z = p := by
    by_contra he
    exact (hSlope z (hIn _ ⟨hz.1, hz.2.le⟩) he (fun hzQ => hz.2.ne (congrArg f hzQ))).ne' h
  obtain ⟨⟨t₀, ht₀, ε₀, hε₀, hEsc₀⟩, t₁, ht₁, ε₁, hε₁, hEsc₁⟩ :=
    exists_uniform_escape_of_compact_unique_morse_sheets f hf W Φ hΦ hZero hFlow hAdd hNonneg
      hCompact hx hPos hUnique hUpper hLower hK₀ hK₁ hSheet₀ hSheet₁
  let a := f p - min η ε₁ / 2
  let b := f q + min η ε₀ / 2
  have hA : a ∈ Ioo (f p - η) (f p) := by
    have hp : 0 < min η ε₁ := lt_min hη.1 hε₁
    have hm : min η ε₁ ≤ η := min_le_left _ _
    dsimp [a]
    constructor <;> linarith
  have hB : b ∈ Ioo (f q) (f q + η) := by
    have hp : 0 < min η ε₀ := lt_min hη.1 hε₀
    have hm : min η ε₀ ≤ η := min_le_left _ _
    dsimp [b]
    constructor <;> linarith
  have haEsc : f p - ε₁ ≤ a := by dsimp [a]; linarith [min_le_right η ε₁]
  have hbEsc : b ≤ f q + ε₀ := by dsimp [b]; linarith [min_le_right η ε₀]
  have hCont (z : M) : Continuous (fun t => f (Φ (z, t))) :=
    hf.continuous.comp (hΦ.continuous.comp (continuous_const.prodMk continuous_id))
  refine ⟨a, hA.2, b, hB.1, ?_, ?_⟩
  · intro z hz
    have hStart : f (Φ (z, 0)) ≤ b := by
      rw [hZero, (hSheet₀ z hz).1]
      exact (hx.2.trans hB.1).le
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht₀ (hCont z).continuousOn
      ⟨hStart, hbEsc.trans (hEsc₀ z hz)⟩
    change f (Φ (z, s)) = b at hs
    refine ⟨s, hs, hSlope _ ?_ ?_ ?_⟩
    · change f (Φ (z, s)) ∈ Icc (f p - η) (f q + η)
      rw [hs]
      exact ⟨(sub_le_self _ hη.1.le).trans (hpq.trans hB.1).le, hB.2.le⟩
    · exact fun he => (hpq.trans hB.1).ne ((congrArg f he).symm.trans hs)
    · exact fun he => hB.1.ne ((congrArg f he).symm.trans hs)
  · intro z hz
    have hStart : a ≤ f (Φ (z, 0)) := by
      rw [hZero, (hSheet₁ z hz).1]
      exact (hA.2.trans hx.1).le
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht₁ (hCont z).continuousOn
      ⟨(hEsc₁ z hz).trans haEsc, hStart⟩
    change f (Φ (z, s)) = a at hs
    refine ⟨s, hs, hSlope _ ?_ ?_ ?_⟩
    · change f (Φ (z, s)) ∈ Icc (f p - η) (f q + η)
      rw [hs]
      exact ⟨hA.1.le, (hA.2.trans hpq).le.trans (le_add_of_nonneg_right hη.1.le)⟩
    · exact fun he => hA.2.ne (hs.symm.trans (congrArg f he))
    · exact fun he => (hA.2.trans hpq).ne (hs.symm.trans (congrArg f he))

set_option maxHeartbeats 4200000 in
/-- Transport compact pieces of the two gradient sheets
to common levels beyond the critical heights, retaining
closed embeddings and ambient smooth maps along the flow. -/
theorem exists_transported_compact_sheets_beyond_unique_morse_connection
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞
      (fun y => Bundle.TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    {x p q : M} (hx : f x ∈ Ioo (f p) (f q))
    (hUnique : ∀ z, f z = f x → Tendsto (fun t => Φ (z, t)) atBot (𝓝 p) →
      Tendsto (fun t => Φ (z, t)) atTop (𝓝 q) → z = x)
    (hFinite : {z | mfderiv (Model D) R f z = 0}.Finite)
    (hOnly : ∀ z, mfderiv (Model D) R f z = 0 → f z ∈ Icc (f p) (f q) → z = p ∨ z = q)
    (hWide : ∃ ε > 0, ∀ z, f z ∈ Icc (f p - ε) (f q + ε) →
      mfderiv (Model D) R f z ≠ 0 → (0 : ℝ) < mfderiv (Model D) R f z (W z))
    {K₀ K₁ : Set M} (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁)
    (hSheet₀ : ∀ z ∈ K₀, f z = f x ∧ z ≠ x ∧ Tendsto (fun t => Φ (z, t)) atBot (𝓝 p))
    (hSheet₁ : ∀ z ∈ K₁, f z = f x ∧ z ≠ x ∧ Tendsto (fun t => Φ (z, t)) atTop (𝓝 q)) :
    ∃ a < f p, ∃ b > f q, ∃ j₀ : C(K₀, {z : M // f z = b}), ∃ j₁ : C(K₁, {z : M // f z = a}),
      IsClosedEmbedding j₀ ∧ IsClosedEmbedding j₁ ∧
      (∀ x : K₀, ∃ t, (j₀ x).val = Φ (x.val, t)) ∧
      (∀ x : K₁, ∃ t, (j₁ x).val = Φ (x.val, t)) ∧
      ∃ (S₀ S₁ : M → M) (U₀ U₁ : Set M),
        IsOpen U₀ ∧ IsOpen U₁ ∧ K₀ ⊆ U₀ ∧ K₁ ⊆ U₁ ∧
        ContMDiffOn (Model D) (Model D) ∞ S₀ U₀ ∧
        ContMDiffOn (Model D) (Model D) ∞ S₁ U₁ ∧
        (∀ x : K₀, S₀ x.val = (j₀ x).val) ∧ ∀ x : K₁, S₁ x.val = (j₁ x).val := by
  letI : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀
  letI : CompactSpace K₁ := isCompact_iff_compactSpace.mp hK₁
  let e₀ : C(K₀, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let e₁ : C(K₁, M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨a, ha, b, hb, hHit₀, hHit₁⟩ :=
    exists_transverse_hits_beyond_unique_morse_connection f hf W Φ hΦ hZero hFlow hAdd hNonneg
      hCompact hx hUnique hFinite hOnly hWide hK₀ hK₁ hSheet₀ hSheet₁
  obtain ⟨ε, hε, hWide⟩ := hWide
  have hReg (z : M) (hz : f z = f x) : (0 : ℝ) < mfderiv (Model D) R f z (W z) := by
    have hR : f z ∈ Ioo (f p) (f q) := hz.symm ▸ hx
    apply hWide z ⟨(sub_le_self _ hε.le).trans hR.1.le, hR.2.le.trans (le_add_of_nonneg_right hε.le)⟩
    intro he
    rcases hOnly z he (Ioo_subset_Icc_self hR) with h | h
    · exact hR.1.ne (congrArg f h).symm
    · exact hR.2.ne (congrArg f h)
  obtain ⟨j₀, hj₀, hOrb₀, _, _, S₀, U₀, hU₀, hRange₀, hS₀, hJ₀⟩ :=
    exists_closedEmbedding_transverse_orbit_height_transport f hf W hW Φ hΦ hZero hFlow hAdd hNonneg
      e₀ Subtype.val_injective (fun z => (hSheet₀ z.val z.property).1)
      (fun z => hReg z.val (hSheet₀ z.val z.property).1) (fun z => hHit₀ z.val z.property)
  obtain ⟨j₁, hj₁, hOrb₁, _, _, S₁, U₁, hU₁, hRange₁, hS₁, hJ₁⟩ :=
    exists_closedEmbedding_transverse_orbit_height_transport f hf W hW Φ hΦ hZero hFlow hAdd hNonneg
      e₁ Subtype.val_injective (fun z => (hSheet₁ z.val z.property).1)
      (fun z => hReg z.val (hSheet₁ z.val z.property).1) (fun z => hHit₁ z.val z.property)
  exact ⟨a, ha, b, hb, j₀, j₁, hj₀, hj₁, hOrb₀, hOrb₁, S₀, S₁, U₀, U₁, hU₀, hU₁,
    fun z hz => hRange₀ ⟨⟨z, hz⟩, rfl⟩, fun z hz => hRange₁ ⟨⟨z, hz⟩, rfl⟩, hS₀, hS₁, hJ₀, hJ₁⟩

end

end Uniruledness.AbelianCover
