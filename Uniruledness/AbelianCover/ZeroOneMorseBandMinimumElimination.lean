import Uniruledness.AbelianCover.MorseMinimumUniqueSaddleConnection
import Uniruledness.AbelianCover.MorseMinimumCancellationByLowering

/-! Cancel the highest minimum of a connected zero-one
Morse band within the given band, retaining every other
critical point except its cancelling saddle. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 12800000 in
/-- A maximum-height minimum in an index-ordered connected
band of zero- and one-handles can be cancelled with a
saddle. The change is supported in the open band and
preserves the remaining critical germs. -/
theorem exists_cancel_highest_minimum_in_connected_zero_one_morse_band
    (f : M → ℝ) (hf : ContMDiff (J I) R ∞ f)
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J I) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (J I) R f p = 0})
    (hMorse : ∀ p, mfderiv (J I) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0).det)
    {a b : ℝ} (hab : a < b) (hConn : IsPreconnected (f ⁻¹' Ioo a b))
    (hRa : ∀ x, f x = a → mfderiv (J I) R f x ≠ 0)
    (hRb : ∀ x, f x = b → mfderiv (J I) R f x ≠ 0)
    (hOrder : ∀ x y, mfderiv (J I) R f x = 0 → mfderiv (J I) R f y = 0 →
      f x < f y → morseCriticalIndex (I := I) f x ≤ morseCriticalIndex (I := I) f y)
    (hLow : ∀ x, mfderiv (J I) R f x = 0 → f x ∈ Icc a b → morseCriticalIndex (I := I) f x < 2)
    (hIncoming : (f ⁻¹' {a}).Nonempty)
    {d : ℕ} (hd : 1 < d) (hDim : Fintype.card I = d + 1)
    {p : M} (hp : mfderiv (J I) R f p = 0) (hpBand : f p ∈ Icc a b)
    (hpIndex : morseCriticalIndex (I := I) f p = 0)
    (hLast : ∀ x, mfderiv (J I) R f x = 0 → f x ∈ Icc a b →
      morseCriticalIndex (I := I) f x = 0 → f x ≤ f p) :
    ∃ (q : M) (g : M → ℝ), mfderiv (J I) R f q = 0 ∧ f q ∈ Ioo (f p) b ∧
      morseCriticalIndex (I := I) f q = 1 ∧
      ContMDiff (J I) R ∞ g ∧ (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧
      (∃ K : Set M, IsCompact K ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo a b) ∧ MapsTo g K (Ioo a b)) ∧
      {x | mfderiv (J I) R g x = 0} = {x | mfderiv (J I) R f x = 0} \ {p, q} ∧
      ∀ x ∈ {x | mfderiv (J I) R g x = 0}, g =ᶠ[𝓝 x] f := by
  classical
  let Crit := {x : M // mfderiv (J I) R f x = 0}
  let p' : Crit := ⟨p, hp⟩
  let H (x : Crit) := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f x.val) 0
  obtain ⟨hH, c, U, G, hCharts, hPos, hNo⟩ :=
    exists_proper_morse_flow_without_index_one_connections_in_band f hf hCompact hFinite hDistinct
      hMorse hRa hRb hDim
  let D (x : Crit) := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H x) (hH x) i}
  let E (x : Crit) := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H x) (hH x) i}
  have hD (x : Crit) : finrank ℝ (D x) = morseCriticalIndex (I := I) f x.val :=
    (morseCriticalIndex_eq_finrank f x.val (hH x)).symm
  have hSum (x : Crit) : finrank ℝ (D x) + finrank ℝ (E x) = d + 1 := by
    rw [← hDim]
    simp only [D, E, finrank_euclideanSpace, Fintype.card_subtype_compl]
    exact Nat.add_sub_of_le (Fintype.card_subtype_le (morseNegativeEigenvalue (H x) (hH x)))
  have hPa : a < f p := hpBand.1.lt_of_ne (fun h => hRa p h.symm hp)
  obtain ⟨x, hx⟩ := hIncoming
  have hxa : f x = a := hx
  have hSlope := hPos x ⟨hxa.ge, hxa.trans_le hab.le⟩ (hRa x hxa)
  obtain ⟨hDom, τ, _, hHit, _⟩ := exists_smooth_transverse_flow_height_time f hf G.field G.smooth_field
    G.flow G.smooth_flow G.flow_zero G.integral_curve G.flow_add G.nonnegative_height
  let S := (fun t : ℝ => (x, t)) ⁻¹' transverseFlowHeightDomain f G.field G.flow
  have hS : IsOpen S := hDom.preimage (continuous_const.prodMk continuous_id)
  have haS : a ∈ S := ⟨0, (congrArg f (G.flow_zero x)).trans hxa, by rw [G.flow_zero]; exact hSlope⟩
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds haS)
  let t := a + min ε (f p - a) / 2
  have ht : t ∈ Ioo a (f p) := by
    have hmin := lt_min hε (sub_pos.mpr hPa)
    have hle := min_le_right ε (f p - a)
    dsimp [t]
    exact ⟨by linarith, by linarith⟩
  have htS : t ∈ S := by
    apply hBall
    rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
    have h := min_le_left ε (f p - a)
    dsimp [t]
    linarith
  have hBelow : (f ⁻¹' Ioo a (f p)).Nonempty := by
    refine ⟨G.flow (x, τ (x, t)), ?_⟩
    change f (G.flow (x, τ (x, t))) ∈ Ioo a (f p)
    rw [show f (G.flow (x, τ (x, t))) = t from (hHit (x, t) htS).1]
    exact ht
  obtain ⟨q, m, hqBand, hqIndex, hm, _, hUnique⟩ :=
    exists_unique_morse_connection_from_minimum_in_connected_zero_one_band f hf hCompact hFinite
      hDistinct hab hConn hRa hRb hOrder hLow c (fun x => (hCharts x).2.2.2.2.2.1)
      (fun x => (hCharts x).2.2.2.1) (fun x => (hCharts x).2.2.2.2.2.2.1) hD
      U (fun x => (hCharts x).1) (fun x => (hCharts x).2.1) (fun x => (hCharts x).2.2.1)
      G (fun x => (hCharts x).2.2.2.2.2.2.2) hPos hNo p' hpBand hpIndex hBelow
  have hpq : f p < f q.val := hm.1.trans hm.2
  have hqB : f q.val < b := hqBand.2.lt_of_ne (fun he => hRb q.val he q.property)
  have hNo' (x : M) (hx : mfderiv (J I) R f x = 0) (h : f x ∈ Ioo (f p) (f q.val)) :
      ¬ G.connects x q.val := by
    have hxBand : f x ∈ Icc a b := ⟨hPa.le.trans h.1.le, h.2.le.trans hqBand.2⟩
    have hNe : morseCriticalIndex (I := I) f x ≠ 0 := fun h0 => h.1.not_ge (hLast x hx hxBand h0)
    have hI := hLow x hx hxBand
    have hIx : morseCriticalIndex (I := I) f x = 1 := by omega
    exact hNo ⟨x, hx⟩ q hxBand hqBand h.2 hIx hqIndex
  have hFixed (x : M) (hx : mfderiv (J I) R f x = 0) (t : ℝ) : G.flow (x, t) = x := by
    let y : Crit := ⟨x, hx⟩
    obtain ⟨hO, hyU, hSub, h₀, _, _, _, hMatch⟩ := hCharts y
    have hZero : G.field x = 0 :=
      (hMatch x hyU).trans (morseChartGradientField_eq_zero_at_center (F := I → ℝ) (c y) h₀)
    exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (G.smooth_field.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) (G.integral_curve x)
      (isMIntegralCurve_const hZero) (G.flow_zero x)) t
  let : Subsingleton (D p') := Module.finrank_zero_iff.mp ((hD p').trans hpIndex)
  have hIndex : finrank ℝ (D q) = finrank ℝ (D p') + 1 := by
    rw [hD q, hD p', hpIndex, hqIndex]
  have hCoindex : finrank ℝ (E p') = finrank ℝ (E q) + 1 := by linarith [hSum p', hSum q, hIndex]
  obtain ⟨hUp, hpU, hUSp, h₀p, hc₀, hci₀, hHeight₀, hMatch₀⟩ := hCharts p'
  obtain ⟨hUq, hqU, hUSq, h₀q, hc₁, hci₁, hHeight₁, hMatch₁⟩ := hCharts q
  obtain ⟨g, hg, hCompactG, hOff, hCrit, hGerm⟩ :=
    exists_cancel_minimum_and_index_one_pair_by_height_lowering f hf hCompact hFinite hDistinct G hPos
      hp q.property hPa hpq hqB hFixed hNo' hm hUnique hd hDim (hSum p') hIndex hCoindex
      (c p') (c q) hc₀ hci₀ hc₁ hci₁ h₀p h₀q hHeight₀ hHeight₁ hUp hUq hpU hqU hUSp hUSq hMatch₀ hMatch₁
  exact ⟨q.val, g, q.property, ⟨hpq, hqB⟩, hqIndex, hg, hCompactG, hOff, hCrit, hGerm⟩

end

end Uniruledness.AbelianCover
