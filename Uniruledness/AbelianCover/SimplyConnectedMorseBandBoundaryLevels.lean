import Uniruledness.AbelianCover.MorseBandLevelPathConnected

/-! A simply connected Morse band with complementary critical indices
at least three has a simply connected regular upper boundary. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev J (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

variable {I M : Type} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold (J I) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- A regular lower level of a simply connected band is simply
connected when every critical index is at least three. -/
theorem simplyConnectedSpace_heightBandLowerLevel_of_high_indices
    (f : M → ℝ) (hf : ContMDiff (J I) R ∞ f)
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J I) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (J I) R f p = 0})
    (hMorse : ∀ p, mfderiv (J I) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0).det)
    {a b : ℝ} (hab : a < b)
    (hRegA : ∀ y, f y = a → mfderiv (J I) R f y ≠ 0)
    (hRegB : ∀ y, f y = b → mfderiv (J I) R f y ≠ 0)
    (hIndex : ∀ y, f y ∈ Icc a b → mfderiv (J I) R f y = 0 →
      3 ≤ morseCriticalIndex (I := I) f y)
    (hL : Nonempty {x : M // f x = a}) (hSC : SimplyConnectedSpace ↥(f ⁻¹' Icc a b)) :
    SimplyConnectedSpace {x : M // f x = a} := by
  let : SimplyConnectedSpace ↥(f ⁻¹' Icc a b) := hSC
  have hPath := pathConnectedSpace_heightBandLowerLevel_of_indices_ge_two f hf hCompact hFinite hDistinct hMorse
    hab hRegA hRegB (fun y hy hc => (by decide : 2 ≤ 3).trans (hIndex y hy hc)) hL inferInstance
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨hPath, ?_⟩
  intro o p
  let i := heightBandLowerLevelInclusion f hab.le
  have h := (fundamentalGroup_heightBandLowerLevelInclusion_bijective f hf hCompact hFinite hDistinct hMorse
      hab hRegA hRegB hIndex o).injective
    (Subsingleton.elim (FundamentalGroup.map i o (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))
      (FundamentalGroup.map i o 1))
  exact Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath h)

set_option maxHeartbeats 6500000 in
/-- Reverse the height to obtain the upper-level conclusion whenever
all critical indices of the original band have coindex at least three. -/
theorem simplyConnectedSpace_heightBandUpperLevel_of_high_coindices
    (f : M → ℝ) (hf : ContMDiff (J I) R ∞ f)
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J I) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (J I) R f p = 0})
    (hMorse : ∀ p, mfderiv (J I) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0).det)
    {a b : ℝ} (hab : a < b)
    (hRegA : ∀ y, f y = a → mfderiv (J I) R f y ≠ 0)
    (hRegB : ∀ y, f y = b → mfderiv (J I) R f y ≠ 0)
    (hIndex : ∀ y, f y ∈ Icc a b → mfderiv (J I) R f y = 0 →
      morseCriticalIndex (I := I) f y + 3 ≤ Fintype.card I)
    (hU : Nonempty {x : M // f x = b}) (hSC : SimplyConnectedSpace ↥(f ⁻¹' Icc a b)) :
    SimplyConnectedSpace {x : M // f x = b} := by
  have hBand (l u : ℝ) : (-f) ⁻¹' Icc l u = f ⁻¹' Icc (-u) (-l) := by
    ext x
    change (l ≤ -f x ∧ -f x ≤ u) ↔ (-u ≤ f x ∧ f x ≤ -l)
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hCrit (x : M) : mfderiv (J I) R (-f) x = 0 ↔ mfderiv (J I) R f x = 0 := by
    let d : (I → ℝ) →L[ℝ] ℝ := mfderiv (J I) R f x
    let e : (I → ℝ) →L[ℝ] ℝ := mfderiv (J I) R (-f) x
    have he : e = -d := mfderiv_neg
    change e = 0 ↔ d = 0
    rw [he, neg_eq_zero]
  have hSet : {p | mfderiv (J I) R (-f) p = 0} = {p | mfderiv (J I) R f p = 0} := Set.ext hCrit
  have hM (x : M) (hx : mfderiv (J I) R (-f) x = 0) :
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) (-f) x) 0).det :=
    (morseCriticalIndex_neg f hf x ((hCrit x).mp hx) (hMorse x ((hCrit x).mp hx))).2
  have hIx (x : M) (hx : (-f) x ∈ Icc (-b) (-a)) (he : mfderiv (J I) R (-f) x = 0) :
      3 ≤ morseCriticalIndex (I := I) (-f) x := by
    have h₀ := (hCrit x).mp he
    have h₁ : f x ∈ Icc a b := by
      change -f x ∈ Icc (-b) (-a) at hx
      exact ⟨by simpa only [neg_neg] using neg_le_neg hx.2, by simpa only [neg_neg] using neg_le_neg hx.1⟩
    have h₂ := (morseCriticalIndex_neg f hf x h₀ (hMorse x h₀)).1
    have h₃ := hIndex x h₁ h₀
    omega
  have hLevel : {x : M | f x = b} = {x : M | (-f) x = -b} := Set.ext fun x => neg_inj.symm
  have hReverse : (-f) ⁻¹' Icc (-b) (-a) = f ⁻¹' Icc a b := by rw [hBand, neg_neg, neg_neg]
  let E := Homeomorph.setCongr hLevel
  have hNew := simplyConnectedSpace_heightBandLowerLevel_of_high_indices (-f) hf.neg
    (fun l u => (hBand l u).symm ▸ hCompact (-u) (-l)) (hSet.symm ▸ hFinite)
    (fun x hx y hy he => hDistinct ((hCrit x).mp hx) ((hCrit y).mp hy) (neg_injective he)) hM
    (neg_lt_neg hab) (fun x hx he => hRegB x (neg_injective hx) ((hCrit x).mp he))
    (fun x hx he => hRegA x (neg_injective hx) ((hCrit x).mp he)) hIx (hU.map E) (hReverse.symm ▸ hSC)
  exact E.toHomotopyEquiv.simplyConnectedSpace_iff.mpr hNew

end

end Uniruledness.AbelianCover
