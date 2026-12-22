import Uniruledness.AbelianCover.SmoothTransverseFlowHeight
import Uniruledness.AbelianCover.BackwardEscapeFromMorseCriticalSheets
import Mathlib.Topology.Homotopy.Basic

/-! Push maps below a regular level along a gradient-like
flow. The homotopy is fixed where the map already lies
below the cut and remains in the original compact band. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {D M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

/-- Inclusion of the lower part of a height band into the
original band. -/
def heightBandLowerInclusion (f : M → ℝ) {a c b : ℝ} (hcb : c ≤ b) :
    C(↥(f ⁻¹' Icc a c), ↥(f ⁻¹' Icc a b)) :=
  ⟨Set.inclusion (preimage_mono (Icc_subset_Icc_right hcb)), continuous_inclusion _⟩

set_option maxHeartbeats 7000000 in
/-- A map whose points above a regular height have
transverse hits on that height can be pushed down in the
band relative to the points already below the cut. -/
theorem exists_homotopicRel_into_lower_band_of_transverse_flow_hits
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞ (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve («I» := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hSlope : ∀ y, f y = c → (0 : ℝ) < mfderiv (Model D) R f y (W y))
    {P : Type*} [TopologicalSpace P] (F : C(P, ↥(f ⁻¹' Icc a b)))
    (hReach : ∀ x, c < f (F x).val → ((F x).val, c) ∈ transverseFlowHeightDomain f W Φ) :
    ∃ G : C(P, ↥(f ⁻¹' Icc a c)),
      F.HomotopicRel ((heightBandLowerInclusion f hcb).comp G) {x | f (F x).val ≤ c} := by
  classical
  obtain ⟨_, τ, hτ, hHit, _⟩ :=
    exists_smooth_transverse_flow_height_time f hf W hW Φ hΦ hZero hFlow hAdd hNonneg
  let e (x : P) := (F x).val
  have he : Continuous e := continuous_subtype_val.comp F.continuous
  have hBand (x : P) : f (e x) ∈ Icc a b := (F x).property
  let h (x : P) := f (e x)
  let L := h ⁻¹' Iic c
  let U := h ⁻¹' Ici c
  have hh : Continuous h := hf.continuous.comp he
  have hL : IsClosed L := isClosed_Iic.preimage hh
  have hU : IsClosed U := isClosed_Ici.preimage hh
  have hDomain (x : P) (hx : x ∈ U) : (e x, c) ∈ transverseFlowHeightDomain f W Φ := by
    rcases (show c ≤ h x from hx).eq_or_lt with hx | hx
    · exact ⟨0, (congrArg f (hZero (e x))).trans hx.symm, by rw [hZero]; exact hSlope _ hx.symm⟩
    · exact hReach x hx
  have hAtZero (x : P) (hx : h x = c) : τ (e x, c) = 0 := by
    have hD := hDomain x hx.ge
    exact ((hHit _ hD).2.2 0 ((congrArg f (hZero (e x))).trans hx)).symm
  let T (x : P) := if c < h x then τ (e x, c) else 0
  have hTLow (x : P) (hx : x ∈ L) : T x = 0 := ite_eq_right hx.not_gt
  have hTHigh (x : P) (hx : x ∈ U) : T x = τ (e x, c) := by
    rcases (show c ≤ h x from hx).eq_or_lt with hx | hx
    · exact (hTLow x hx.symm.le).trans (hAtZero x hx.symm).symm
    · exact if_pos hx
  have hTCont : Continuous T := by
    have hLeft : ContinuousOn T L := continuous_const.continuousOn.congr hTLow
    have hRight : ContinuousOn T U :=
      (hτ.continuousOn.comp (he.prodMk continuous_const).continuousOn hDomain).congr hTHigh
    have hCover : L ∪ U = univ := eq_univ_of_forall (fun x => le_total (h x) c)
    exact continuousOn_univ.mp (hCover ▸ hLeft.union_of_isClosed hRight hL hU)
  have hTNonpos (x : P) : T x ≤ 0 := by
    by_cases hx : c < h x
    · have hV : f (Φ (e x, τ (e x, c))) = c := (hHit _ (hDomain x hx.le)).1
      rw [← hTHigh x hx.le] at hV
      by_contra! ht
      have hm := monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp)) W Φ hFlow hNonneg (e x) ht.le
      change f (Φ (e x, 0)) ≤ f (Φ (e x, T x)) at hm
      rw [hV, hZero] at hm
      exact hx.not_ge hm
    · exact (hTLow x (le_of_not_gt hx)).le
  let path (z : ↥unitInterval × P) := Φ (e z.2, z.1.val * T z.2)
  have hPath : Continuous path := hΦ.continuous.comp
    ((he.comp continuous_snd).prodMk ((continuous_subtype_val.comp continuous_fst).mul (hTCont.comp continuous_snd)))
  have hPathBand (z : ↥unitInterval × P) : path z ∈ f ⁻¹' Icc a b := by
    let x := z.2
    by_cases hx : c < h x
    · have hV : f (Φ (e x, τ (e x, c))) = c := (hHit _ (hDomain x hx.le)).1
      rw [← hTHigh x hx.le] at hV
      have hUpper : z.1.val * T x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos z.1.property.1 (hTNonpos x)
      have hLower : T x ≤ z.1.val * T x := by
        simpa only [one_mul] using mul_le_mul_of_nonpos_right z.1.property.2 (hTNonpos x)
      have hm := monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp)) W Φ hFlow hNonneg (e x)
      refine ⟨hac.trans ((hV.symm.trans_le (hm hLower))), ?_⟩
      have hz : f (Φ (e x, 0)) ≤ b := by rw [hZero]; exact (hBand x).2
      exact (hm hUpper).trans hz
    · have hE : path z = e x := by
        change Φ (e x, z.1.val * T x) = e x
        rw [hTLow x (le_of_not_gt hx), mul_zero, hZero]
      exact hE.symm ▸ hBand x
  have hEnd (x : P) : path (1, x) ∈ f ⁻¹' Icc a c := by
    refine ⟨(hPathBand (1, x)).1, ?_⟩
    change f (Φ (e x, 1 * T x)) ≤ c
    rw [one_mul]
    by_cases hx : c < h x
    · have hV : f (Φ (e x, τ (e x, c))) = c := (hHit _ (hDomain x hx.le)).1
      rw [hTHigh x hx.le, hV]
    · rw [hTLow x (le_of_not_gt hx), hZero]
      exact le_of_not_gt hx
  let G : C(P, ↥(f ⁻¹' Icc a c)) :=
    ⟨fun x => ⟨path (1, x), hEnd x⟩,
      (hPath.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨G, ⟨{
    toHomotopy := {
      toFun := fun z => ⟨path z, hPathBand z⟩
      continuous_toFun := hPath.subtype_mk _
      map_zero_left := fun x => Subtype.ext ?_
      map_one_left := fun x => Subtype.ext rfl }
    prop' := fun t x hx => Subtype.ext ?_ }⟩⟩
  · change Φ (e x, 0 * T x) = e x
    rw [zero_mul, hZero]
  · change Φ (e x, t.val * T x) = e x
    rw [hTLow x hx, mul_zero, hZero]


set_option maxHeartbeats 6500000 in
/-- A map avoiding the backward limit sheets of critical
points above a regular cut is homotopic into the lower band
relative to all points already below the cut. -/
theorem exists_homotopicRel_into_lower_morse_band_of_avoiding_critical_sheets
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (hW : ContMDiff (Model D) ((Model D).prod (Model D)) ∞ (fun y => TotalSpace.mk' D y (W y)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve («I» := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hK : IsCompact (f ⁻¹' Icc c b))
    (hDistinct : InjOn f {y | mfderiv (Model D) R f y = 0})
    (hPos : ∀ y, f y ∈ Icc c b → mfderiv (Model D) R f y ≠ 0 →
      (0 : ℝ) < mfderiv (Model D) R f y (W y))
    (hSlope : ∀ y, f y = c → (0 : ℝ) < mfderiv (Model D) R f y (W y))
    {P : Type*} [TopologicalSpace P] (F : C(P, ↥(f ⁻¹' Icc a b)))
    (hAvoid : ∀ x, c < f (F x).val → ∀ p, f p ∈ Icc c b → mfderiv (Model D) R f p = 0 →
      ¬ Tendsto (fun t => Φ ((F x).val, t)) atBot (𝓝 p)) :
    ∃ G : C(P, ↥(f ⁻¹' Icc a c)),
      F.HomotopicRel ((heightBandLowerInclusion f hcb).comp G) {x | f (F x).val ≤ c} := by
  apply exists_homotopicRel_into_lower_band_of_transverse_flow_hits f hf W hW Φ hΦ hZero hFlow
    hAdd hNonneg hac hcb hSlope F
  intro x hx
  let y := (F x).val
  have hy : f y ≤ b := (F x).property.2
  have hsub : f ⁻¹' Icc c (f y) ⊆ f ⁻¹' Icc c b := preimage_mono (Icc_subset_Icc_right hy)
  have hK' := hK.of_isClosed_subset (isClosed_Icc.preimage hf.continuous) hsub
  rcases gradient_orbit_descends_past_or_converges_to_critical_point f hf W Φ hΦ.continuous
      hZero hFlow hAdd hNonneg hK' hDistinct (fun q hq => hPos q (hsub hq)) with
    ⟨t, ht, hLow⟩ | ⟨p, hp, hCrit, hLim⟩
  · have hCont : Continuous (fun s : ℝ => f (Φ (y, s))) :=
      hf.continuous.comp (hΦ.continuous.comp (continuous_const.prodMk continuous_id))
    have hHigh : c ≤ f (Φ (y, 0)) := by
      rw [hZero]
      exact hx.le
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht hCont.continuousOn ⟨hLow.le, hHigh⟩
    exact ⟨s, hs, hSlope _ hs⟩
  · exact (hAvoid x hx p (hsub hp) hCrit hLim).elim

end

end Uniruledness.AbelianCover
