import Uniruledness.AbelianCover.EqualIndexMorseCriticalValueCoalescence
import Uniruledness.AbelianCover.IndexTwoCommonLevelSurgery

/-! A finite consecutive band of index-two critical points is an
actual simultaneous framed circle surgery on one regular level. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := J ℝ

variable {I M ι : Type} [Fintype I] [DecidableEq I] [Finite ι] [Nonempty ι]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

set_option maxHeartbeats 6000000 in
/-- Simultaneously lower all index-two points of a compact band and
realize their common critical level with their actual disjoint framed
attaching tubes. The modified height retains the marked outer levels
and all the original critical points and Hessians. -/
theorem exists_common_level_surgery_of_finite_index_two_band
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {x | mfderiv (J (I → ℝ)) R f x = 0}.Finite)
    (hDistinct : InjOn f {x | mfderiv (J (I → ℝ)) R f x = 0})
    (hMorse : ∀ x, mfderiv (J (I → ℝ)) R f x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x) 0).det)
    (hDim : Fintype.card I = 7)
    {l c a u : ℝ} (hlc : l < c) (hca : c < a)
    (p : ι → M) (hp : Injective p)
    (hVal : ∀ i, f (p i) ∈ Ioo a u)
    (hCrit : ∀ i, mfderiv (J (I → ℝ)) R f (p i) = 0)
    (hIndex : ∀ i, morseCriticalIndex (I := I) f (p i) = 2)
    (hOnly : ∀ x, f x ∈ Icc l u → mfderiv (J (I → ℝ)) R f x = 0 → x ∈ range p) :
    ∃ g : M → ℝ, ContMDiff (J (I → ℝ)) R ∞ g ∧ (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧
      {x | mfderiv (J (I → ℝ)) R g x = 0} = {x | mfderiv (J (I → ℝ)) R f x = 0} ∧
      (∀ i, g (p i) = a) ∧
      (∀ x, mfderiv (J (I → ℝ)) R f x = 0 → x ∉ range p → g x = f x) ∧
      (∀ x, mfderiv (J (I → ℝ)) R f x = 0 →
        morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g x) 0 =
          morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x) 0) ∧
      (∃ K : Set M, IsCompact K ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo l u) ∧ MapsTo g K (Ioo l u)) ∧
      HasIndexTwoCommonLevelSurgery (I := I) g p a (min (a - l) (u - a)) := by
  obtain ⟨g, hg, hCg, hCritG, hValueG, hOther, hHess, hSupport⟩ :=
    exists_coalesced_equal_positive_index_morse_critical_values (d := 6) (k := 1)
      f hf hCompact hFinite hDistinct hMorse hDim hlc hca p hp hVal hCrit hIndex hOnly
  have hCritP (i : ι) : mfderiv (J (I → ℝ)) R g (p i) = 0 :=
    show p i ∈ {x | mfderiv (J (I → ℝ)) R g x = 0} from hCritG.symm ▸ (hCrit i)
  have hMorseG (i : ι) : IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g (p i)) 0).det := by
    rw [hHess (p i) (hCrit i)]
    exact hMorse (p i) (hCrit i)
  have hIndexG (i : ι) : morseCriticalIndex (I := I) g (p i) = 2 :=
    (morseCriticalIndex_eq_of_hessian_eq (hHess _ (hCrit i))).trans (hIndex i)
  have hau : a < u := (hVal (Classical.choice inferInstance)).1.trans (hVal (Classical.choice inferInstance)).2
  have hWidth : 0 < min (a - l) (u - a) := lt_min (sub_pos.mpr (hlc.trans hca)) (sub_pos.mpr hau)
  have hAll (x : M) (hx : g x = a) (hc : mfderiv (J (I → ℝ)) R g x = 0) : x ∈ range p := by
    by_contra he
    have hxF : mfderiv (J (I → ℝ)) R f x = 0 :=
      show x ∈ {x | mfderiv (J (I → ℝ)) R f x = 0} from hCritG ▸ hc
    have hEq : f x = a := (hOther x hxF he).symm.trans hx
    exact he (hOnly x (hEq.symm ▸ ⟨(hlc.trans hca).le, hau.le⟩) hxF)
  exact ⟨g, hg, hCg, hCritG, hValueG, hOther, hHess, hSupport,
    exists_framed_circle_surgeries_realizing_indexTwo_critical_level_within g hg hCg
      (hCritG.symm ▸ hFinite) hDim p hp a hValueG hCritP hMorseG hIndexG hWidth hAll⟩

end

end Uniruledness.AbelianCover
