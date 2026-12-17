import Uniruledness.AbelianCover.MorseBandLevelFundamentalGroup

/-! Path connectivity of the ends of Morse bands whose
handles have index at least two in the appropriate direction. -/

namespace Uniruledness.AbelianCover

open Function Set
open scoped ContDiff Manifold

noncomputable section

variable {ι M : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]

private abbrev J (ι : Type) [Fintype ι] := 𝓘(ℝ, ι → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

/-- Path connectivity is preserved by homotopy equivalence. -/
theorem pathConnectedSpace_of_homotopyEquiv
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X]
    (H : ContinuousMap.HomotopyEquiv X Y) : PathConnectedSpace Y := by
  refine ⟨(inferInstance : Nonempty X).map H.toFun, fun y z => ?_⟩
  let G := H.right_inv.some
  exact (show Joined y (H.toFun (H.invFun y)) from ⟨G.symm.evalAt y⟩).trans
    ((PathConnectedSpace.joined (H.invFun y) (H.invFun z)).map H.toFun.continuous |>.trans
      (show Joined (H.toFun (H.invFun z)) z from ⟨G.evalAt z⟩))

/-- A nonempty lower level of a path connected Morse
band with handles of index at least two is path connected. -/
theorem pathConnectedSpace_heightBandLowerLevel_of_indices_ge_two
    (f : M → ℝ) (hf : ContMDiff (J ι) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J ι) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (J ι) R f p = 0})
    (hMorse : ∀ p, mfderiv (J ι) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := ι) f p) 0).det)
    {a b : ℝ} (hab : a < b)
    (hRegA : ∀ y, f y = a → mfderiv (J ι) R f y ≠ 0)
    (hRegB : ∀ y, f y = b → mfderiv (J ι) R f y ≠ 0)
    (hIndex : ∀ y, f y ∈ Icc a b → mfderiv (J ι) R f y = 0 →
      2 ≤ morseCriticalIndex («I» := ι) f y)
    (hL : Nonempty {x : M // f x = a})
    (hPath : PathConnectedSpace ↥(f ⁻¹' Icc a b)) :
    PathConnectedSpace {x : M // f x = a} := by
  obtain ⟨δ, hδ, hReg⟩ := exists_closed_regular_height_window f hFinite a hRegA
  let c := (a + min b (a + δ)) / 2
  have hm : a < min b (a + δ) := lt_min hab (by linarith)
  have hAc : a < c := by dsimp [c]; linarith
  have hCb : c < b := by dsimp [c]; linarith [min_le_left b (a + δ)]
  have hCδ : c < a + δ := by dsimp [c]; linarith [min_le_right b (a + δ)]
  have hRegC (x : M) (hx : f x = c) : mfderiv (J ι) R f x ≠ 0 :=
    hReg x (hx.symm ▸ ⟨by linarith, hCδ.le⟩)
  obtain ⟨H, _⟩ := exists_compactRegularBand_retract_to_lower_level f hf
    (show a ∈ Ioo (a - δ) (a + δ) from ⟨by linarith, by linarith⟩)
    (show c ∈ Ioo (a - δ) (a + δ) from ⟨by linarith, hCδ⟩)
    hAc.le (hCompact _ _) hReg
  obtain ⟨x⟩ := hL
  have hx : x.val ∈ f ⁻¹' Icc a c := ⟨x.property.ge, x.property.trans_le hAc.le⟩
  let : PathConnectedSpace ↥(f ⁻¹' Icc a c) :=
    pathConnectedSpace_lower_morse_band_of_indices_ge_two f hf hCompact hFinite hDistinct hMorse
      hAc hCb hRegA hRegB hRegC (fun y hy hp => hIndex y ⟨hAc.le.trans hy.1, hy.2⟩ hp)
      ⟨x.val, hx⟩ hPath
  exact pathConnectedSpace_of_homotopyEquiv H

/-- The nonempty upper level of a path connected band
of index-one handles in dimension at least three is path connected. -/
theorem pathConnectedSpace_heightBandUpperLevel_of_index_one
    (f : M → ℝ) (hf : ContMDiff (J ι) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J ι) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (J ι) R f p = 0})
    (hMorse : ∀ p, mfderiv (J ι) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := ι) f p) 0).det)
    {a b : ℝ} (hab : a < b)
    (hRegA : ∀ y, f y = a → mfderiv (J ι) R f y ≠ 0)
    (hRegB : ∀ y, f y = b → mfderiv (J ι) R f y ≠ 0)
    (hDim : 3 ≤ Fintype.card ι)
    (hIndex : ∀ y, f y ∈ Icc a b → mfderiv (J ι) R f y = 0 →
      morseCriticalIndex («I» := ι) f y = 1)
    (hU : Nonempty {x : M // f x = b})
    (hPath : PathConnectedSpace ↥(f ⁻¹' Icc a b)) :
    PathConnectedSpace {x : M // f x = b} := by
  have hBand (l u : ℝ) : (-f) ⁻¹' Icc l u = f ⁻¹' Icc (-u) (-l) := by
    ext x
    change (l ≤ -f x ∧ -f x ≤ u) ↔ (-u ≤ f x ∧ f x ≤ -l)
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hCrit (x : M) : mfderiv (J ι) R (-f) x = 0 ↔ mfderiv (J ι) R f x = 0 := by
    let d : (ι → ℝ) →L[ℝ] ℝ := mfderiv (J ι) R f x
    let e : (ι → ℝ) →L[ℝ] ℝ := mfderiv (J ι) R (-f) x
    have h : e = -d := mfderiv_neg
    change e = 0 ↔ d = 0
    rw [h, neg_eq_zero]
  have hSet : {p | mfderiv (J ι) R (-f) p = 0} = {p | mfderiv (J ι) R f p = 0} :=
    Set.ext hCrit
  have hM (x : M) (hx : mfderiv (J ι) R (-f) x = 0) :
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := ι) (-f) x) 0).det :=
    (morseCriticalIndex_neg f hf x ((hCrit x).mp hx) (hMorse x ((hCrit x).mp hx))).2
  have hIx (x : M) (hx : (-f) x ∈ Icc (-b) (-a)) (he : mfderiv (J ι) R (-f) x = 0) :
      2 ≤ morseCriticalIndex («I» := ι) (-f) x := by
    have h₀ := (hCrit x).mp he
    have h₁ : f x ∈ Icc a b := by
      change -f x ∈ Icc (-b) (-a) at hx
      exact ⟨by simpa only [neg_neg] using neg_le_neg hx.2,
        by simpa only [neg_neg] using neg_le_neg hx.1⟩
    have h₂ := (morseCriticalIndex_neg f hf x h₀ (hMorse x h₀)).1
    rw [hIndex x h₁ h₀] at h₂
    omega
  have hLevel : {x : M | f x = b} = {x : M | (-f) x = -b} :=
    Set.ext fun x => neg_inj.symm
  have hReverse : (-f) ⁻¹' Icc (-b) (-a) = f ⁻¹' Icc a b := by
    rw [hBand, neg_neg, neg_neg]
  have hPath' : PathConnectedSpace ↥((-f) ⁻¹' Icc (-b) (-a)) := hReverse.symm ▸ hPath
  let E := Homeomorph.setCongr hLevel
  have hU' : Nonempty {x : M // (-f) x = -b} := hU.map E
  have hY := pathConnectedSpace_heightBandLowerLevel_of_indices_ge_two (-f) hf.neg
    (fun l u => (hBand l u).symm ▸ hCompact (-u) (-l)) (hSet.symm ▸ hFinite)
    (fun x hx y hy he => hDistinct ((hCrit x).mp hx) ((hCrit y).mp hy) (neg_injective he))
    hM (neg_lt_neg hab)
    (fun x hx he => hRegB x (neg_injective hx) ((hCrit x).mp he))
    (fun x hx he => hRegA x (neg_injective hx) ((hCrit x).mp he)) hIx hU' hPath'
  let : PathConnectedSpace {x : M // (-f) x = -b} := hY
  exact pathConnectedSpace_of_homotopyEquiv E.symm.toHomotopyEquiv

end

end Uniruledness.AbelianCover
