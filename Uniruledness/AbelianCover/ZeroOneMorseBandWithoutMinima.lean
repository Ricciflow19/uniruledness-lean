import Uniruledness.AbelianCover.ZeroOneMorseBandMinimumElimination

/-! Repeatedly cancelling the highest minimum removes all
zero-handles of a connected zero-one band, preserving
the band and all remaining critical germs. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 16500000 in
set_option maxRecDepth 1800 in
/-- Remove all the zero-handles of an index-ordered
connected zero-one Morse band with nonempty incoming
level. The perturbation has compact support in the
original open band, and every remaining critical point
retains its original height germ. -/
theorem exists_remove_all_minima_in_connected_zero_one_morse_band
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
    {d : ℕ} (hd : 1 < d) (hDim : Fintype.card I = d + 1) :
    ∃ g : M → ℝ, ContMDiff (J I) R ∞ g ∧ (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧
      (∃ K : Set M, IsCompact K ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo a b) ∧ MapsTo g K (Ioo a b)) ∧
      {x | mfderiv (J I) R g x = 0} ⊆ {x | mfderiv (J I) R f x = 0} ∧
      (∀ x ∈ {x | mfderiv (J I) R g x = 0}, g =ᶠ[𝓝 x] f) ∧
      ∀ x, mfderiv (J I) R g x = 0 → g x ∈ Icc a b → morseCriticalIndex (I := I) g x = 1 := by
  classical
  let crit (g : M → ℝ) := {x | mfderiv (J I) R g x = 0}
  let Min (g : M → ℝ) := {x ∈ crit g | g x ∈ Icc a b ∧ morseCriticalIndex (I := I) g x = 0}
  let good (g : M → ℝ) :=
    ContMDiff (J I) R ∞ g ∧ (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧
      (∃ K : Set M, IsCompact K ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo a b) ∧ MapsTo g K (Ioo a b)) ∧
      crit g ⊆ crit f ∧ ∀ x ∈ crit g, g =ᶠ[𝓝 x] f
  have hFacts (g : M → ℝ) (hG : good g) :
      (∀ x ∈ crit g, morseCriticalIndex (I := I) g x = morseCriticalIndex (I := I) f x) ∧
      ∀ x, x ∈ crit g → g x ∈ Icc a b → morseCriticalIndex (I := I) g x < 2 := by
    obtain ⟨_, _, ⟨K, _, hEq, hF, hG⟩, hSub, hGerm⟩ := hG
    have hBand := (height_bands_eq_of_eq_off_support_in_open_height_window f g hEq hF hG).2
    have hEqIndex (x : M) (hx : x ∈ crit g) :
        morseCriticalIndex (I := I) g x = morseCriticalIndex (I := I) f x :=
      morseCriticalIndex_eq_of_hessian_eq (centeredMorseHessian_eq_of_add_constant_germ
        (show g =ᶠ[𝓝 x] fun y => f y + 0 from (hGerm x hx).mono fun y hy => hy.trans (add_zero (f y)).symm))
    exact ⟨hEqIndex, fun x hx hBandG => (hEqIndex x hx).trans_lt (hLow x (hSub hx)
      (show x ∈ f ⁻¹' Icc a b from hBand ▸ (show x ∈ g ⁻¹' Icc a b from hBandG)))⟩
  have hStep (g : M → ℝ) (hG : good g) (hMin : (Min g).Nonempty) :
      ∃ j : M → ℝ, good j ∧ (crit j).ncard < (crit g).ncard := by
    obtain ⟨hIdx, hLowG⟩ := hFacts g hG
    obtain ⟨hg, hCg, ⟨K, hK, hEq, hFK, hGK⟩, hSub, hGerm⟩ := hG
    have hFin : (crit g).Finite := hFinite.subset hSub
    have hFinMin : (Min g).Finite := hFin.subset (fun _ hx => hx.1)
    obtain ⟨p, hp, hpMax⟩ := hFinMin.isCompact.exists_isMaxOn hMin hg.continuous.continuousOn
    have hBands := height_bands_eq_of_eq_off_support_in_open_height_window f g hEq hFK hGK
    have hReg (r : ℝ) (hr : r = a ∨ r = b) (hR : ∀ x, f x = r → mfderiv (J I) R f x ≠ 0)
        (x : M) (hx : g x = r) : mfderiv (J I) R g x ≠ 0 := by
      have hxK : x ∉ K := by
        intro h
        have hi := hGK h
        rw [hx] at hi
        rcases hr with rfl | rfl
        · exact lt_irrefl _ hi.1
        · exact lt_irrefl _ hi.2
      have he : g =ᶠ[𝓝 x] f := (hK.isClosed.isOpen_compl.eventually_mem hxK).mono hEq
      rw [he.mfderiv_eq]
      exact hR x ((he.eq_of_nhds).symm.trans hx)
    have hIn : (g ⁻¹' {a}).Nonempty := by
      obtain ⟨x, hx⟩ := hIncoming
      have hxK : x ∉ K := fun h => (hFK h).1.ne (show a = f x from (show f x = a from hx).symm)
      exact ⟨x, (hEq hxK).trans (show f x = a from hx)⟩
    have hM (x : M) (hx : x ∈ crit g) :
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g x) 0).det := by
      have hEq' := centeredMorseHessian_eq_of_add_constant_germ (I := I)
        (show g =ᶠ[𝓝 x] fun y => f y + 0 from (hGerm x hx).mono fun y hy => hy.trans (add_zero (f y)).symm)
      rw [hEq']
      exact hMorse x (hSub hx)
    have hOrd (x y : M) (hx : x ∈ crit g) (hy : y ∈ crit g) (hxy : g x < g y) :
        morseCriticalIndex (I := I) g x ≤ morseCriticalIndex (I := I) g y := by
      rw [hIdx x hx, hIdx y hy]
      exact hOrder x y (hSub hx) (hSub hy)
        (((hGerm x hx).eq_of_nhds).symm.trans_lt (hxy.trans_eq (hGerm y hy).eq_of_nhds))
    obtain ⟨q, j, hq, _, _, hj, hCj, ⟨L, hL, hJOff, hGL, hJL⟩, hJ, hGermJ⟩ :=
      exists_cancel_highest_minimum_in_connected_zero_one_morse_band g hg hCg hFin
        (fun x hx y hy he => hDistinct (hSub hx) (hSub hy)
          (((hGerm x hx).eq_of_nhds).symm.trans (he.trans (hGerm y hy).eq_of_nhds)))
        hM hab (hBands.1.symm ▸ hConn) (hReg a (Or.inl rfl) hRa) (hReg b (Or.inr rfl) hRb)
        hOrd hLowG hIn hd hDim hp.1 hp.2.1 hp.2.2 (fun x hx hb hi => hpMax ⟨hx, hb, hi⟩)
    have hSubJG : crit j ⊆ crit g := by
      change crit j = crit g \ {p, q} at hJ
      rw [hJ]
      exact sdiff_subset
    have hjGerm (x : M) (hx : x ∈ crit j) : j =ᶠ[𝓝 x] f :=
      (hGermJ x hx).trans (hGerm x (hSubJG hx))
    have hJSupport : ∃ T : Set M, IsCompact T ∧ EqOn j f Tᶜ ∧
        MapsTo f T (Ioo a b) ∧ MapsTo j T (Ioo a b) := by
      refine ⟨K ∪ L, hK.union hL, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
      · exact (hJOff (fun h => hx (Or.inr h))).trans (hEq (fun h => hx (Or.inl h)))
      · rcases hx with h | h
        · exact hFK h
        · change x ∈ f ⁻¹' Ioo a b
          rw [← hBands.1]
          exact hGL h
      · by_cases h : x ∈ L
        · exact hJL h
        · exact (hJOff h).symm ▸ hGK (hx.resolve_right h)
    have hSSub : crit j ⊂ crit g := by
      refine ssubset_iff_subset_ne.mpr ⟨hSubJG, ?_⟩
      intro he
      have hpOut : p ∉ crit j := by
        change crit j = crit g \ {p, q} at hJ
        rw [hJ]
        exact fun h => h.2 (Or.inl rfl)
      exact hpOut (he.symm ▸ hp.1)
    exact ⟨j, ⟨hj, hCj, hJSupport, hSubJG.trans hSub, hjGerm⟩, ncard_lt_ncard hSSub hFin⟩
  have hStart : good f := ⟨hf, hCompact,
    ⟨∅, isCompact_empty, fun _ _ => rfl, mapsTo_empty _ _, mapsTo_empty _ _⟩,
    Subset.rfl, fun _ _ => Filter.EventuallyEq.rfl⟩
  have hFinish (n : ℕ) : ∀ g, good g → (crit g).ncard = n →
      ∃ j, good j ∧ Min j = ∅ := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro g hg he
      by_cases hm : (Min g).Nonempty
      · obtain ⟨j, hj, hlt⟩ := hStep g hg hm
        exact ih (crit j).ncard (hlt.trans_eq he) j hj rfl
      · exact ⟨g, hg, Set.not_nonempty_iff_eq_empty.mp hm⟩
  obtain ⟨g, hG, hMin⟩ := hFinish (crit f).ncard f hStart rfl
  have hFactsG := (hFacts g hG).2
  obtain ⟨hg, hCg, hSupport, hSub, hGerm⟩ := hG
  refine ⟨g, hg, hCg, hSupport, hSub, hGerm, fun x hx hb => ?_⟩
  have hi := hFactsG x hx hb
  have hne : morseCriticalIndex (I := I) g x ≠ 0 := by
    intro he
    exact notMem_empty x (hMin ▸ (show x ∈ Min g from ⟨hx, hb, he⟩))
  omega

end

end Uniruledness.AbelianCover
