import Uniruledness.AbelianCover.AnisotropicMorseTubeCancellation
import Uniruledness.AbelianCover.LoweringExtendedMorseHeight
import Uniruledness.AbelianCover.TruncatedExtendedMorseTubeHeight

/-! An anisotropic lowering cancels the extended Morse pair
inside an open height window under a bound on the negative radius. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {E V D M : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev J (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev R := J ℝ

set_option maxHeartbeats 9800000 in
/-- The critical pair is cancelled inside a height window when the
negative squared radius and the room below the lower point dominate
the critical height gap. Any positive radius of the other factor suffices. -/
theorem exists_cancel_anisotropic_morse_tube_in_height_window :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : M → ℝ), ContMDiff (J D) R ∞ f →
      ∀ (p q : M), f p < f q →
      ∀ (T : OpenPartialHomeomorph (ℝ × (E × V)) M),
      ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ T T.source →
      ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ T.symm T.target →
      ∀ l u rNegative rPositive a b : ℝ, l < 0 → 1 < u → 0 < rNegative → 0 < rPositive →
      f q < b → C * (f q - f p) < min (rNegative ^ 2) (f p - a) →
      Icc l u ×ˢ (closedBall (0 : E) rNegative ×ˢ closedBall (0 : V) rPositive) ⊆ T.source →
      T (0, 0) = p → T (1, 0) = q →
      {x ∈ T.target | mfderiv (J D) R f x = 0} = {p, q} →
      let H := extendedConnectingOrbitHeight (f p) (f q) 1
      f q < H l → H u < f p →
      (∀ z ∈ T.source, f (T z) = H z.1 + quadraticMorseFunction z.2) →
      ∃ g : M → ℝ, ContMDiff (J D) R ∞ g ∧
        (∃ K ⊆ T.target, IsCompact K ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo a b) ∧ MapsTo g K (Ioo a b)) ∧
        {x | mfderiv (J D) R g x = 0} = {x | mfderiv (J D) R f x = 0} \ {p, q} := by
  obtain ⟨C, hC, hLower⟩ := exists_anisotropic_separable_morse_tube_lowering (E := E) (V := V) (D := D) (M := M)
  refine ⟨C, hC, ?_⟩
  intro f hf p q hpq T hT hTi l u rNegative rPositive a b hl hu hrNeg hrPos hb hGap hDomain hp hq hCrit
  dsimp only
  intro hLeft hRight hProfile
  let H := extendedConnectingOrbitHeight (f p) (f q) 1
  have hH : ContDiff ℝ ∞ H := contDiff_extendedConnectingOrbitHeight hpq.le 1
  set sNeg := (C * (f q - f p) + min (rNegative ^ 2) (f p - a)) / 2 with hsNeg
  have hsNeg₀ : 0 < sNeg := by linarith [mul_pos hC (sub_pos.mpr hpq)]
  have hsNegR : sNeg < rNegative ^ 2 := (show sNeg < min (rNegative ^ 2) (f p - a) by linarith).trans_le
    (min_le_left _ _)
  have hsNegL : sNeg < f p - a := (show sNeg < min (rNegative ^ 2) (f p - a) by linarith).trans_le
    (min_le_right _ _)
  have hsNegGap : f q - f p < sNeg / C := (lt_div_iff₀ hC).mpr (by linarith)
  let sPos := min (rPositive ^ 2 / 2) ((b - f q) / 2)
  have hsPos₀ : 0 < sPos := lt_min (half_pos (sq_pos_of_pos hrPos)) (half_pos (sub_pos.mpr hb))
  have hsPosR : sPos < rPositive ^ 2 :=
    (min_le_left _ _).trans_lt (half_lt_self (sq_pos_of_pos hrPos))
  have hsPosU : sPos < b - f q := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hb))
  let η := min ((H l - f q) / 2) (min ((f p - H u) / 2)
    (min ((f p - a - sNeg) / 2) (min ((b - f q - sPos) / 2) ((sNeg / C - (f q - f p)) / 4))))
  have hη : 0 < η := lt_min (half_pos (sub_pos.mpr hLeft)) (lt_min (half_pos (sub_pos.mpr hRight))
    (lt_min (half_pos (sub_pos.mpr hsNegL)) (lt_min (half_pos (sub_pos.mpr hsPosU))
      (div_pos (sub_pos.mpr hsNegGap) (by norm_num)))))
  have hηL : η ≤ (H l - f q) / 2 := min_le_left _ _
  have hηU : η ≤ (f p - H u) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηNeg : η ≤ (f p - a - sNeg) / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηPos : η ≤ (b - f q - sPos) / 2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηGap : η ≤ (sNeg / C - (f q - f p)) / 4 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hL' : f q + η < H l := by linarith
  have hU' : H u < f p - η := by linarith
  obtain ⟨l', hl', u', hu', hHeightL, hHeightU, hRange⟩ :=
    exists_truncated_extended_morse_height_interval hpq zero_le_one hl hu hη hL' hU'
  have hlu' : l' < u' := hl'.2.trans (zero_lt_one.trans hu'.1)
  obtain ⟨β, hβ, hβSupp, hβNeg, hβDer⟩ :=
    exists_smooth_lowering_of_extended_morse_height hpq zero_le_one hl'.2 hu'.1 (hHeightU.trans_lt (sub_lt_self _ hη))
  have hβU : β u' = 0 := by
    have hEv : β =ᶠ[𝓝[>] u'] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hβSupp s (fun ht => hs.not_ge ht.2)
    exact tendsto_nhds_unique hβ.continuous.continuousWithinAt (tendsto_const_nhds.congr' hEv.symm)
  have hMon : AntitoneOn (H + β) (Icc l' u') := by
    refine (strictAntiOn_of_deriv_neg (convex_Icc _ _) (hH.continuous.add hβ.continuous).continuousOn ?_).antitoneOn
    intro t ht
    rw [deriv_add (hH.differentiable (by simp) t) (hβ.differentiable (by simp) t)]
    exact hβDer t (interior_subset ht)
  have hMin (t : ℝ) (ht : t ∈ Icc l' u') : f p - η ≤ H t + β t := by
    have he := hMon ht (right_mem_Icc.mpr hlu'.le) ht.2
    change H u' + β u' ≤ H t + β t at he
    rwa [show H u' = f p - η from hHeightU, hβU, add_zero] at he
  let A := Icc l' u' ×ˢ (closedBall (0 : E) (Real.sqrt sNeg) ×ˢ closedBall (0 : V) (Real.sqrt sPos))
  let K := T '' A
  have hDom : A ⊆ T.source := (Set.prod_mono (Icc_subset_Icc hl'.1.le hu'.2.le)
    (Set.prod_mono (closedBall_subset_closedBall (Real.sqrt_le_iff.mpr ⟨hrNeg.le, hsNegR.le⟩))
      (closedBall_subset_closedBall (Real.sqrt_le_iff.mpr ⟨hrPos.le, hsPosR.le⟩)))).trans hDomain
  have hβB (t : ℝ) (ht : t ∈ Icc l' u') :
      -(Real.sqrt sNeg ^ 2 / C) < β t ∧ β t ≤ 0 ∧ deriv H t + deriv β t ≠ 0 := by
    refine ⟨?_, hβNeg t, (hβDer t ht).ne⟩
    rw [Real.sq_sqrt hsNeg₀.le]
    linarith [hMin t ht, (hRange ht).2, hηGap, hη, hsNegGap]
  obtain ⟨g, hg, hK, hEq, hLocal, hRemoved⟩ :=
    hLower f hf T hT hTi l' u' (Real.sqrt sNeg) (Real.sqrt sPos) (Real.sqrt_pos.mpr hsNeg₀)
      (Real.sqrt_pos.mpr hsPos₀) hDom H β hH hβ hProfile hβSupp hβB
  have hKT : K ⊆ T.target := fun _ ⟨z, hz, he⟩ => he ▸ T.map_source (hDom hz)
  have hImages (x : M) (hx : x ∈ K) : f x ∈ Ioo a b ∧ g x ∈ Ioo a b := by
    obtain ⟨z, hz, rfl⟩ := hx
    have hTwo := hLocal (T z) (mem_image_of_mem T hz)
    rw [T.left_inv (hDom hz)] at hTwo
    have hzNeg : ‖z.2.1‖ ^ 2 ≤ sNeg := by
      have he := pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz.2.1) 2
      rwa [Real.sq_sqrt hsNeg₀.le] at he
    have hzPos : ‖z.2.2‖ ^ 2 ≤ sPos := by
      have he := pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz.2.2) 2
      rwa [Real.sq_sqrt hsPos₀.le] at he
    have hfLoc := hProfile z (hDom hz)
    change f (T z) = H z.1 + (‖z.2.2‖ ^ 2 - ‖z.2.1‖ ^ 2) at hfLoc
    have hBelow : a < g (T z) := by
      linarith [hTwo.1, hMin z.1 hz.1, hzNeg, sq_nonneg ‖z.2.2‖]
    have hAbove : f (T z) < b := by
      linarith [(hRange hz.1).2, hzPos, sq_nonneg ‖z.2.1‖]
    exact ⟨⟨hBelow.trans_le hTwo.2, hAbove⟩, ⟨hBelow, hTwo.2.trans_lt hAbove⟩⟩
  have hZero : ((0 : E × V)) ∈ closedBall (0 : E) (Real.sqrt sNeg) ×ˢ closedBall (0 : V) (Real.sqrt sPos) :=
    ⟨mem_closedBall_self (Real.sqrt_nonneg _), mem_closedBall_self (Real.sqrt_nonneg _)⟩
  have hpK : p ∈ K := ⟨(0, 0), ⟨⟨hl'.2.le, zero_le_one.trans hu'.1.le⟩, hZero⟩, hp⟩
  have hqK : q ∈ K := ⟨(1, 0), ⟨⟨hl'.2.le.trans zero_le_one, hu'.1.le⟩, hZero⟩, hq⟩
  refine ⟨g, hg, ⟨K, hKT, hK, hEq, fun x hx => (hImages x hx).1, fun x hx => (hImages x hx).2⟩, hRemoved.trans ?_⟩
  ext x
  change (mfderiv (J D) R f x = 0 ∧ x ∉ K) ↔ (mfderiv (J D) R f x = 0 ∧ x ∉ ({p, q} : Set M))
  constructor
  · rintro ⟨hx, hxK⟩
    refine ⟨hx, ?_⟩
    simpa only [mem_insert_iff, mem_singleton_iff, not_or] using
      And.intro (fun he : x = p => hxK (he.symm ▸ hpK)) (fun he : x = q => hxK (he.symm ▸ hqK))
  · rintro ⟨hx, hxPQ⟩
    refine ⟨hx, fun hxK => hxPQ ?_⟩
    rw [← hCrit]
    exact ⟨hKT hxK, hx⟩

end

end Uniruledness.AbelianCover
