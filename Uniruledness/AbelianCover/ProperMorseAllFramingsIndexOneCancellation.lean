import Uniruledness.AbelianCover.FramedBeltNativeMorsePair
import Uniruledness.AbelianCover.SingleFramedCircleSurgeryCover
import Uniruledness.AbelianCover.ProperMorseGradientFlowCharts
import Uniruledness.AbelianCover.MorseGradientChartFlowCompatibility
import Uniruledness.AbelianCover.UpperIndexOrderedMorseBandPSC

/-! A proper Morse height with one isolated index-one crossing has
an actual canceling framed circle surgery on its upper regular level. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev S (n : ℕ) := J (Fin (n + 3) → ℝ)
private abbrev L (n : ℕ) := J (Fin (n + 2) → ℝ)
private abbrev H (n : ℕ) := J (Euc (n + 2))
private abbrev R := J ℝ

variable {M : Type} {n : ℕ}
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (Fin (n + 3) → ℝ) M] [IsManifold (S n) ∞ M]

/-- A parametrized geometric crossing circle for the index-one belt
has a canceling surgery for every choice of its normal framing
and every admissible radial cutoff. -/
def HasUniversallyCancelingFramedCoreAtMarkedLevel (f : M → ℝ) (t₀ a : ℝ)
    (A₀ : RegularLevelAtlas (I := Fin (n + 3)) f t₀ (n + 2)) : Prop :=
  letI := A₀.chartedSpace
  letI := realLinearChartedSpace (M := {x // f x = t₀}) (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
  ∃ B : RegularLevelAtlas (I := Fin (n + 3)) f a (n + 2),
    letI := B.chartedSpace
    let Mₐ := {x // f x = a}
    letI := realLinearChartedSpace (M := Mₐ) (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
    PositiveJacobianAtlas (H n) Mₐ ∧
    ∃ T₀ : FramedInteriorCircleTube (H n) Mₐ (n + 1),
      ∀ (T : FramedInteriorCircleTube (H n) Mₐ (n + 1)), T.core = T₀.core →
        ∀ (r s : ℝ), 0 < r → r < s → s < T.radius →
          ∀ (ρ : Mₐ → ℝ) (hρ : Continuous ρ),
            (∀ z v, ‖v‖ ≤ s → ρ (T.tube (z, v)) = ‖v‖) →
            ρ ⁻¹' Iio s = T.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) s) →
            Nonempty (FramedCircleFamilySurgeryCover (fun _ : Unit => T) r s
              (circleFamilySurgeryExterior r (fun _ : Unit => hρ)) {x // f x = t₀})

set_option maxHeartbeats 17000000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- Choose a strictly increasing gradient-like flow in the actual
proper Morse charts. No flow or connecting-orbit assumption is needed
in addition to the isolated crossing and its connected lower levels. -/
theorem exists_all_framings_canceling_proper_index_one_crossing
    (hn : 2 ≤ n) (hOrient : PositiveJacobianAtlas (S n) M)
    (f : M → ℝ) (hf : ContMDiff (S n) R ∞ f)
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {x | mfderiv (S n) R f x = 0}.Finite)
    (hMorse : ∀ x, mfderiv (S n) R f x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin (n + 3)) f x) 0).det)
    (p : M) (hpCrit : mfderiv (S n) R f p = 0)
    (hIndex : morseCriticalIndex (I := Fin (n + 3)) f p = 1)
    {t₀ a u : ℝ} (hp : f p ∈ Ioo t₀ a) (hu : a < u)
    (hOnly : ∀ x, f x ∈ Icc t₀ u → mfderiv (S n) R f x = 0 → x = p)
    (hPath : ∀ s ∈ Ioo t₀ (f p), PathConnectedSpace {x : M // f x = s})
    (A₀ : RegularLevelAtlas (I := Fin (n + 3)) f t₀ (n + 2)) :
    HasUniversallyCancelingFramedCoreAtMarkedLevel f t₀ a A₀ := by
  classical
  let Crit := {x : M // mfderiv (S n) R f x = 0}
  let Q (q : Crit) := morseTaylorMatrix (centeredMorseCoordinateFunction (I := Fin (n + 3)) f q.val) 0
  have hCharts (q : Crit) : ∃ hQ : (Q q).IsSymm,
      ∃ c : OpenPartialHomeomorph M
        (EuclideanSpace ℝ {i : Fin (n + 3) // morseNegativeEigenvalue (Q q) hQ i} ×
          EuclideanSpace ℝ {i : Fin (n + 3) // ¬ morseNegativeEigenvalue (Q q) hQ i}),
        q.val ∈ c.source ∧ c q.val = 0 ∧ ContMDiffOn (S n) (J _) ∞ c c.source ∧
        ContMDiffOn (J _) (S n) ∞ c.symm c.target ∧
        ∀ x ∈ c.source, f x = f q.val + quadraticMorseFunction (c x) :=
    exists_manifoldSmoothMorseNormalForm_with_signature f q.val hf q.property (hMorse q.val q.property)
  choose hQ c hpC h₀ hc hci hForm using hCharts
  let D (q : Crit) := EuclideanSpace ℝ {i : Fin (n + 3) // morseNegativeEigenvalue (Q q) (hQ q) i}
  let E (q : Crit) := EuclideanSpace ℝ {i : Fin (n + 3) // ¬ morseNegativeEigenvalue (Q q) (hQ q) i}
  let C (q : Crit) : OpenPartialHomeomorph M (D q × E q) := c q
  obtain ⟨A, U, hU, hPos⟩ := exists_compactGradientLikeFlow_matching_proper_morse_charts f hf hCompact
    hFinite C hc hci hpC h₀ hForm t₀ u
  let q : Crit := ⟨p, hpCrit⟩
  have hD : finrank ℝ (D q) = 1 := (morseCriticalIndex_eq_finrank f p (hQ q)).symm.trans hIndex
  have hDim : finrank ℝ (D q) + finrank ℝ (E q) = n + 3 := by
    change finrank ℝ (EuclideanSpace ℝ {i : Fin (n + 3) // morseNegativeEigenvalue (Q q) (hQ q) i}) +
      finrank ℝ (EuclideanSpace ℝ {i : Fin (n + 3) // ¬ morseNegativeEigenvalue (Q q) (hQ q) i}) = n + 3
    rw [finrank_euclideanSpace, finrank_euclideanSpace, ← Fintype.card_sum,
      Fintype.card_congr (Equiv.sumCompl (morseNegativeEigenvalue (Q q) (hQ q))), Fintype.card_fin]
  have hE : finrank ℝ (E q) = n + 2 := by omega
  let δ := min ((f p - t₀) / 2) ((u - f p) / 2)
  have hδ : 0 < δ := lt_min (half_pos (sub_pos.mpr hp.1)) (half_pos (sub_pos.mpr (hp.2.trans hu)))
  have hδL : t₀ < f p - δ := by
    have h := min_le_left ((f p - t₀) / 2) ((u - f p) / 2)
    dsimp [δ]
    linarith [hp.1]
  have hδU : f p + δ < u := by
    have h := min_le_right ((f p - t₀) / 2) ((u - f p) / 2)
    dsimp [δ]
    linarith [hp.2.trans hu]
  have hStrict (x : M) (hx : f x ∈ Icc t₀ u) (hne : x ≠ p) :
      (0 : ℝ) < mfderiv (S n) R f x (A.field x) := hPos x hx fun hc => hne (hOnly x hx hc)
  have hFlowMatch := morseGradientFlow_eq_quadratic_in_chart_interval (C q) (hci q) A.field A.smooth_field
        A.flow A.flow_zero A.integral_curve (hU q).2.2.2
  have hPosUpper (x : M) (hx : f x ∈ Ioc (f p) u) :
      (0 : ℝ) < mfderiv (S n) R f x (A.field x) :=
    hStrict x ⟨hp.1.le.trans hx.1.le, hx.2⟩ (fun he => hx.1.ne (congrArg f he).symm)
  obtain ⟨_, belt, hBelt, B, hOrientB, T₀, hCross, _, ⟨eBelt, zB, wB, heBelt, hEB, hRangeBelt, hMeetB, hTransB⟩⟩ :=
    exists_framed_morse_belt_for_specified_flow hOrient f hf A hCompact p hp.2 hu hδ
      (fun x hx hDx => hOnly x ⟨hδL.le.trans hx.1, hx.2.trans hδU.le⟩ hDx)
      hPosUpper (fun t ht => hPath t ⟨hδL.trans ht.1, ht.2⟩)
      (C q) (hpC q) (h₀ q) (hc q) (hci q) (hForm q)
      (hU q).1 (hU q).2.1 (hU q).2.2.1 hFlowMatch
      (by omega : 1 < n + 1) (by simp : Fintype.card (Fin (n + 3)) = (n + 1 + 1) + 1) hD hE
  let := A₀.chartedSpace
  let := A₀.isManifold
  let D₀ := diffeomorphToRealLinearChartedSpace (M := {x // f x = t₀}) (n := ∞)
    (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
  let := B.chartedSpace
  let := B.isManifold
  let := realLinearChartedSpace (M := {x // f x = a}) (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
  let := realLinearChartedSpace_isManifold (M := {x // f x = a}) (n := ∞) (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
  have hData : HasSpecifiedMorseBeltCrossingData f A p a B hE T₀.core := by
    refine ⟨belt, hBelt, hOrientB, ?_, eBelt, zB, wB, heBelt, hEB, hRangeBelt, ?_, ?_⟩
    · simpa only [T₀.tube_core] using hCross
    · simpa only [T₀.tube_core] using hMeetB
    · simpa only [T₀.tube_core] using hTransB
  let := realLinearChartedSpace (M := {x // f x = t₀}) (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
  refine ⟨B, hOrientB, T₀, fun T hCore r s hr hrs hs ρ hρ hRadius hBelow => ?_⟩
  have hDataT : HasSpecifiedMorseBeltCrossingData f A p a B hE T.core := hCore.symm ▸ hData
  obtain ⟨e, hES, hET, he, hei, hGraph, W, tW, cW, mW, hHaus, hSigma, F, p₁, p₂, G,
    hF, hpF, hqF, hK, hCrit, hC₁, hC₂, hOrbit, hTube, B₀, B₁, hD₀, hD₁, hCancel⟩ :=
    exists_native_morse_pair_of_specified_framed_belt hn f hf A hCompact p hpCrit hp hu hδ
      (by norm_num : (0 : ℝ) < 1) hδL.le hδU.le hOnly hPosUpper
      (C q) (hpC q) (h₀ q) (hc q) (hci q) (hForm q)
      (hU q).1 (hU q).2.1 (hU q).2.2.1 hFlowMatch hD hE A₀ B T hDataT hr hrs hs ρ hρ hRadius hBelow
  let := circleSurgeryCapEuclideanChartedSpace n s
  let := openOverlapChartedSpace (E := Euc (n + 2)) e
  obtain ⟨d⟩ := hCancel (fun x hx hne => hStrict x ⟨hx.1, hx.2.trans hu.le⟩ hne)
  exact exists_single_framedCircleSurgeryCover_of_gluing T ρ hρ e he hei (d.symm.trans D₀) hGraph

set_option maxHeartbeats 6000000 in
/-- At a later regular level below the next critical point, the last
index-one handle has a canceling framed surgery. The lower marking
is chosen between its critical height and the preceding crossings. -/
theorem exists_all_framings_canceling_last_index_one
    (hn : 2 ≤ n) (hOrient : PositiveJacobianAtlas (S n) M)
    (f : M → ℝ) (hf : ContMDiff (S n) R ∞ f)
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {x | mfderiv (S n) R f x = 0}.Finite)
    (hDistinct : InjOn f {x | mfderiv (S n) R f x = 0})
    (hMorse : ∀ x, mfderiv (S n) R f x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin (n + 3)) f x) 0).det)
    (p : M) (hpCrit : mfderiv (S n) R f p = 0)
    (hIndex : morseCriticalIndex (I := Fin (n + 3)) f p = 1)
    {a t : ℝ} (hp : f p ∈ Ioo a t)
    (hLast : ∀ x, f x ∈ Ioc (f p) t → mfderiv (S n) R f x ≠ 0)
    (hPath : ∀ s ∈ Ioo a (f p), (∀ x, f x = s → mfderiv (S n) R f x ≠ 0) →
      PathConnectedSpace {x : M // f x = s}) :
    ∃ s ∈ Ioo a (f p),
      (∀ x, f x ∈ Icc s t → mfderiv (S n) R f x = 0 → x = p) ∧
      ∃ A₀ : RegularLevelAtlas (I := Fin (n + 3)) f s (n + 2),
        HasUniversallyCancelingFramedCoreAtMarkedLevel f s t A₀ := by
  obtain ⟨ε, hε, hSep⟩ := exists_larger_interval_with_same_finite_points (hFinite.image f) hp.2.le
  let s := max ((a + f p) / 2) (f p - ε / 2)
  let u := t + ε / 2
  have hs : s ∈ Ioo a (f p) := by
    constructor
    · exact (show a < (a + f p) / 2 by linarith [hp.1]).trans_le (le_max_left _ _)
    · exact max_lt (by linarith [hp.1]) (by linarith)
  have hu : t < u := by dsimp [u]; linarith
  have hOnly (x : M) (hx : f x ∈ Icc s u) (hc : mfderiv (S n) R f x = 0) : x = p := by
    have hLo : f p - ε ≤ s := (by linarith : f p - ε ≤ f p - ε / 2).trans (le_max_right _ _)
    have hHi : u ≤ t + ε := by dsimp [u]; linarith
    have hMid := hSep ⟨⟨x, hc, rfl⟩, ⟨hLo.trans hx.1, hx.2.trans hHi⟩⟩
    have he : f x = f p := hMid.1.antisymm' (le_of_not_gt (fun h => hLast x ⟨h, hMid.2⟩ hc))
    exact hDistinct hc hpCrit he
  have hBelow (r : ℝ) (hr : r ∈ Icc s (f p)) (hlt : r < f p) (x : M) (hx : f x = r) :
      mfderiv (S n) R f x ≠ 0 := by
    intro hc
    have he := hOnly x (hx.symm ▸ ⟨hr.1, (hr.2.trans hp.2.le).trans hu.le⟩) hc
    exact hlt.ne (hx.symm.trans (congrArg f he))
  obtain ⟨A₀⟩ := exists_regularLevelAtlas f s (n + 2) (by simp) hf
    (hBelow s ⟨le_rfl, hs.2.le⟩ hs.2)
  refine ⟨s, hs, fun x hx hc => hOnly x ⟨hx.1, hx.2.trans hu.le⟩ hc, A₀, ?_⟩
  exact exists_all_framings_canceling_proper_index_one_crossing hn hOrient f hf hCompact hFinite hMorse
    p hpCrit hIndex ⟨hs.2, hp.2⟩ hu hOnly
    (fun r hr => hPath r ⟨hs.1.trans hr.1, hr.2⟩ (hBelow r ⟨hr.1.le, hr.2.le⟩ hr.2)) A₀

end

end Uniruledness.AbelianCover
