import Uniruledness.AbelianCover.LowerMorseBandFundamentalGroupSurjection
import Uniruledness.AbelianCover.RegularBandLevelRetraction
import Uniruledness.AbelianCover.ReversedMorseIndex

/-! A regular level and its adjacent Morse band have the
same fundamental group when all attached handles have
index at least three in the direction of attachment. -/

namespace Uniruledness.AbelianCover

open Function Set
open scoped ContDiff Manifold

noncomputable section

variable {ι M : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace M]
  [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]

private abbrev J (ι : Type) [Fintype ι] := 𝓘(ℝ, ι → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

/-- Include the lower regular level into its closed band. -/
def heightBandLowerLevelInclusion (f : M → ℝ) {a b : ℝ} (hab : a ≤ b) :
    C({x : M // f x = a}, ↥(f ⁻¹' Icc a b)) :=
  ⟨fun x => ⟨x.val, ⟨x.property.ge, x.property.trans_le hab⟩⟩, continuous_subtype_val.subtype_mk _⟩

/-- Include the upper regular level into its closed band. -/
def heightBandUpperLevelInclusion (f : M → ℝ) {a b : ℝ} (hab : a ≤ b) :
    C({x : M // f x = b}, ↥(f ⁻¹' Icc a b)) :=
  ⟨fun x => ⟨x.val, ⟨hab.trans_eq x.property.symm, x.property.le⟩⟩, continuous_subtype_val.subtype_mk _⟩

set_option maxHeartbeats 9500000 in
/-- High-index attachments preserve the fundamental
group of the lower level under its actual inclusion. -/
theorem fundamentalGroup_heightBandLowerLevelInclusion_bijective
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
      3 ≤ morseCriticalIndex («I» := ι) f y)
    (o : {x : M // f x = a}) :
    Bijective (FundamentalGroup.map (heightBandLowerLevelInclusion f hab.le) o) := by
  obtain ⟨δ, hδ, hReg⟩ := exists_closed_regular_height_window f hFinite a hRegA
  let c := (a + min b (a + δ)) / 2
  have hm : a < min b (a + δ) := lt_min hab (by linarith)
  have hAc : a < c := by dsimp [c]; linarith
  have hCb : c < b := by dsimp [c]; linarith [min_le_left b (a + δ)]
  have hCδ : c < a + δ := by dsimp [c]; linarith [min_le_right b (a + δ)]
  have hRegC (x : M) (hx : f x = c) : mfderiv (J ι) R f x ≠ 0 :=
    hReg x (hx.symm ▸ ⟨by linarith, hCδ.le⟩)
  obtain ⟨H, hH⟩ := exists_compactRegularBand_retract_to_lower_level f hf
    (show a ∈ Ioo (a - δ) (a + δ) from ⟨by linarith, by linarith⟩)
    (show c ∈ Ioo (a - δ) (a + δ) from ⟨by linarith, hCδ⟩)
    hAc.le (hCompact _ _) hReg
  let j := heightBandLowerLevelInclusion f hAc.le
  let k := heightBandLowerInclusion (a := a) f hCb.le
  have hJ : H.invFun = j := ContinuousMap.ext fun x => Subtype.ext (hH x)
  have hLow : Bijective (FundamentalGroup.map j o) := by
    rw [← hJ]
    exact fundamentalGroup_map_bijective_of_homotopyEquiv H.symm o
  have hIdx (y : M) (hy : f y ∈ Icc c b) (hp : mfderiv (J ι) R f y = 0) :
      3 ≤ morseCriticalIndex («I» := ι) f y := hIndex y ⟨hAc.le.trans hy.1, hy.2⟩ hp
  have hHigh : Bijective (FundamentalGroup.map k (j o)) :=
    ⟨fundamentalGroup_heightBandLowerInclusion_injective f hf hCompact hFinite hDistinct hMorse
        hAc hCb hRegA hRegB hRegC hIdx (j o),
      fundamentalGroup_heightBandLowerInclusion_surjective f hf hCompact hFinite hDistinct hMorse
        hAc hCb hRegA hRegB hRegC (fun y hy hp => (by decide : 2 ≤ 3).trans (hIdx y hy hp)) (j o)⟩
  change Bijective (FundamentalGroup.map (k.comp j) o)
  rw [fundamentalGroup_map_comp']
  exact hHigh.comp hLow

set_option maxHeartbeats 10000000 in
/-- Looking down a band of index-one handles in dimension
at least four, the upper level maps isomorphically on
fundamental groups to the band. -/
theorem fundamentalGroup_heightBandUpperLevelInclusion_bijective_of_index_one
    (f : M → ℝ) (hf : ContMDiff (J ι) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J ι) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (J ι) R f p = 0})
    (hMorse : ∀ p, mfderiv (J ι) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := ι) f p) 0).det)
    {a b : ℝ} (hab : a < b)
    (hRegA : ∀ y, f y = a → mfderiv (J ι) R f y ≠ 0)
    (hRegB : ∀ y, f y = b → mfderiv (J ι) R f y ≠ 0)
    (hDim : 4 ≤ Fintype.card ι)
    (hIndex : ∀ y, f y ∈ Icc a b → mfderiv (J ι) R f y = 0 →
      morseCriticalIndex («I» := ι) f y = 1)
    (o : {x : M // f x = b}) :
    Bijective (FundamentalGroup.map (heightBandUpperLevelInclusion f hab.le) o) := by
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
      3 ≤ morseCriticalIndex («I» := ι) (-f) x := by
    have h₀ := (hCrit x).mp he
    have h₁ : f x ∈ Icc a b := by
      change -f x ∈ Icc (-b) (-a) at hx
      exact ⟨by simpa only [neg_neg] using neg_le_neg hx.2,
        by simpa only [neg_neg] using neg_le_neg hx.1⟩
    have h₂ := (morseCriticalIndex_neg f hf x h₀ (hMorse x h₀)).1
    rw [hIndex x h₁ h₀] at h₂
    omega
  let o' : {x : M // (-f) x = -b} := ⟨o.val, congrArg Neg.neg o.property⟩
  let i := heightBandLowerLevelInclusion (-f) (neg_le_neg hab.le)
  have hI : Bijective (FundamentalGroup.map i o') :=
    fundamentalGroup_heightBandLowerLevelInclusion_bijective (-f) hf.neg
      (fun l u => (hBand l u).symm ▸ hCompact (-u) (-l)) (hSet.symm ▸ hFinite)
      (fun x hx y hy he => hDistinct ((hCrit x).mp hx) ((hCrit y).mp hy) (neg_injective he))
      hM (neg_lt_neg hab)
      (fun x hx he => hRegB x (neg_injective hx) ((hCrit x).mp he))
      (fun x hx he => hRegA x (neg_injective hx) ((hCrit x).mp he)) hIx o'
  have hLevel : {x : M | f x = b} = {x : M | (-f) x = -b} :=
    Set.ext fun x => neg_inj.symm
  have hReverse : (-f) ⁻¹' Icc (-b) (-a) = f ⁻¹' Icc a b := by
    rw [hBand, neg_neg, neg_neg]
  let E := Homeomorph.setCongr hLevel
  let F := Homeomorph.setCongr hReverse
  let e : C({x : M // f x = b}, {x : M // (-f) x = -b}) := ⟨E, E.continuous⟩
  let g : C(↥((-f) ⁻¹' Icc (-b) (-a)), ↥(f ⁻¹' Icc a b)) := ⟨F, F.continuous⟩
  have hIsoE := fundamentalGroup_map_bijective_of_homotopyEquiv E.toHomotopyEquiv o
  have hIsoF := fundamentalGroup_map_bijective_of_homotopyEquiv F.toHomotopyEquiv (i o')
  change Bijective (FundamentalGroup.map (g.comp (i.comp e)) o)
  rw [fundamentalGroup_map_comp', fundamentalGroup_map_comp']
  exact hIsoF.comp (hI.comp hIsoE)

end

end Uniruledness.AbelianCover
