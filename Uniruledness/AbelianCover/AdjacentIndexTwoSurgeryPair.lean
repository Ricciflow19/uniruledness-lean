import Uniruledness.AbelianCover.IndexTwoCommonLevelSurgery
import Uniruledness.AbelianCover.ProperMorseReorderingByDimension

/-! Adjacent index-two critical points can be represented by the
actual simultaneous framed circle surgeries of a common level. -/

namespace Uniruledness.AbelianCover

open Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [NormalSpace M] [SigmaCompactSpace M] [ConnectedSpace M]

private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev R := J ℝ
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

set_option maxHeartbeats 14500000 in
/-- Coalesce two adjacent index-two critical values and identify the
resulting crossing with two simultaneous framed circle surgeries.
The critical points, Hessians and all other critical values are
preserved. Outside a compact window containing just the two
critical values, both functions describe the same marked levels. -/
theorem exists_common_level_surgery_of_adjacent_index_two_pair_in_window
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFin : {x | mfderiv (J (I → ℝ)) R f x = 0}.Finite)
    (hInj : InjOn f {x | mfderiv (J (I → ℝ)) R f x = 0})
    (hMorse : ∀ x, mfderiv (J (I → ℝ)) R f x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x) 0).det)
    (hDim : Fintype.card I = 7)
    {p q : {x : M // mfderiv (J (I → ℝ)) R f x = 0}}
    (hpq : f p.val < f q.val)
    (hAdjacent : ∀ x : {x : M // mfderiv (J (I → ℝ)) R f x = 0}, f x.val ∉ Ioo (f p.val) (f q.val))
    (hpIndex : morseCriticalIndex (I := I) f p.val = 2)
    (hqIndex : morseCriticalIndex (I := I) f q.val = 2) :
    ∃ ε > 0, ∃ g : M → ℝ, ContMDiff (J (I → ℝ)) R ∞ g ∧
      (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧ g p.val = f p.val ∧ g q.val = f p.val ∧
      {x | mfderiv (J (I → ℝ)) R g x = 0} = {x | mfderiv (J (I → ℝ)) R f x = 0} ∧
      (∀ x : {x : M // mfderiv (J (I → ℝ)) R f x = 0}, x ≠ q → g x.val = f x.val) ∧
      (∀ x : {x : M // mfderiv (J (I → ℝ)) R f x = 0},
        morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g x.val) 0 =
          morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x.val) 0) ∧
      (∀ x, mfderiv (J (I → ℝ)) R f x = 0 → f x ∈ Icc (f p.val - ε) (f q.val + ε) →
        x = p.val ∨ x = q.val) ∧
      (∃ K : Set M, IsCompact K ∧ EqOn g f Kᶜ ∧
        MapsTo f K (Ioo (f p.val - ε) (f q.val + ε / 2)) ∧
        MapsTo g K (Ioo (f p.val - ε) (f q.val + ε / 2))) ∧
      HasIndexTwoCommonLevelSurgery (I := I) g (fun i : Bool => if i then q.val else p.val) (f p.val)
        (min 1 (min ε (f q.val + ε / 2 - f p.val))) := by
  obtain ⟨hH, hLower⟩ := exists_properMorse_lower_adjacent_critical_value_in_window_of_dimension f hf
    hCompact hFin hInj hMorse
  let H (x : {x : M // mfderiv (J (I → ℝ)) R f x = 0}) :=
    morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f x.val) 0
  let E (x : {x : M // mfderiv (J (I → ℝ)) R f x = 0}) :=
    EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H x) (hH x) i}
  let V (x : {x : M // mfderiv (J (I → ℝ)) R f x = 0}) :=
    EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H x) (hH x) i}
  have hRankE (x : {x : M // mfderiv (J (I → ℝ)) R f x = 0}) :
      Module.finrank ℝ (E x) = morseCriticalIndex (I := I) f x.val :=
    (morseCriticalIndex_eq_finrank f x.val (hH x)).symm
  have hRankBoth (x : {x : M // mfderiv (J (I → ℝ)) R f x = 0}) :
      Module.finrank ℝ (E x) + Module.finrank ℝ (V x) = 7 := by
    change Module.finrank ℝ (EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H x) (hH x) i}) +
      Module.finrank ℝ (EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H x) (hH x) i}) = 7
    rw [finrank_euclideanSpace, finrank_euclideanSpace, Fintype.card_subtype_compl, ← hDim]
    exact Nat.add_sub_of_le (Fintype.card_subtype_le _)
  have hV : Module.finrank ℝ (V p) = 4 + 1 := by
    have he := hRankBoth p
    rw [hRankE p, hpIndex] at he
    omega
  have hE : Module.finrank ℝ (E q) = 1 + 1 := (hRankE q).trans hqIndex
  obtain ⟨ε, hε, hWindow, hLower'⟩ := hLower p q hpq hAdjacent 4 1 6 hV hE hDim (by decide)
  obtain ⟨g, hg, hCg, hGP, hGQ, hSupp, hCritG, hOther, hHess, _⟩ :=
    hLower' (f p.val) ⟨by linarith, le_rfl⟩ (f q.val + ε / 2) (by linarith)
  have hWidth : 0 < min 1 (min ε (f q.val + ε / 2 - f p.val)) :=
    lt_min zero_lt_one (lt_min hε (by linarith))
  let points (i : Bool) : M := if i then q.val else p.val
  have hNe : p.val ≠ q.val := fun e => hpq.ne (congrArg f e)
  have hPoints : Injective points := by
    intro i j h
    cases i <;> cases j
    · rfl
    · exact (hNe h).elim
    · exact (hNe h.symm).elim
    · rfl
  have hAt (i : Bool) : g (points i) = f p.val := by
    cases i <;> assumption
  have hCritP (x : {x : M // mfderiv (J (I → ℝ)) R f x = 0}) :
      mfderiv (J (I → ℝ)) R g x.val = 0 :=
    show x.val ∈ {z | mfderiv (J (I → ℝ)) R g z = 0} from
      hCritG.symm ▸ (show x.val ∈ {z | mfderiv (J (I → ℝ)) R f z = 0} from x.property)
  have hMP (x : {x : M // mfderiv (J (I → ℝ)) R f x = 0}) :
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g x.val) 0).det := by
    rw [hHess]
    exact hMorse x.val x.property
  have hIG (x : {x : M // mfderiv (J (I → ℝ)) R f x = 0}) :
      morseCriticalIndex (I := I) g x.val = morseCriticalIndex (I := I) f x.val :=
    morseCriticalIndex_eq_of_hessian_eq (hHess x)
  have hAll (x : M) (hx : g x = f p.val) (hxC : mfderiv (J (I → ℝ)) R g x = 0) :
      x ∈ range points := by
    have hxF : mfderiv (J (I → ℝ)) R f x = 0 :=
      show x ∈ {z | mfderiv (J (I → ℝ)) R f z = 0} from
        hCritG ▸ (show x ∈ {z | mfderiv (J (I → ℝ)) R g z = 0} from hxC)
    let z : {x : M // mfderiv (J (I → ℝ)) R f x = 0} := ⟨x, hxF⟩
    by_cases he : z = q
    · exact ⟨true, (congrArg Subtype.val he).symm⟩
    · have hxP : x = p.val := hInj hxF p.property ((hOther z he).symm.trans hx)
      exact ⟨false, hxP.symm⟩
  have hSurgery := exists_framed_circle_surgeries_realizing_indexTwo_critical_level_within g hg hCg
    (hCritG.symm ▸ hFin) hDim points hPoints (f p.val) hAt
    (fun i => by cases i; exact hCritP p; exact hCritP q)
    (fun i => by cases i; exact hMP p; exact hMP q)
    (fun i => by cases i; exact (hIG p).trans hpIndex; exact (hIG q).trans hqIndex)
    hWidth hAll
  exact ⟨ε, hε, g, hg, hCg, hGP, hGQ, hCritG, hOther, hHess, hWindow, hSupp, hSurgery⟩

set_option maxHeartbeats 14500000 in
/-- Coalesce two adjacent index-two critical values and identify the
resulting crossing with two simultaneous framed circle surgeries.
The critical points, Hessians and all other critical values are
preserved. -/
theorem exists_common_level_surgery_of_adjacent_index_two_pair
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFin : {x | mfderiv (J (I → ℝ)) R f x = 0}.Finite)
    (hInj : InjOn f {x | mfderiv (J (I → ℝ)) R f x = 0})
    (hMorse : ∀ x, mfderiv (J (I → ℝ)) R f x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x) 0).det)
    (hDim : Fintype.card I = 7)
    {p q : {x : M // mfderiv (J (I → ℝ)) R f x = 0}}
    (hpq : f p.val < f q.val)
    (hAdjacent : ∀ x : {x : M // mfderiv (J (I → ℝ)) R f x = 0}, f x.val ∉ Ioo (f p.val) (f q.val))
    (hpIndex : morseCriticalIndex (I := I) f p.val = 2)
    (hqIndex : morseCriticalIndex (I := I) f q.val = 2) :
    ∃ g : M → ℝ, ContMDiff (J (I → ℝ)) R ∞ g ∧
      (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧ g p.val = f p.val ∧ g q.val = f p.val ∧
      {x | mfderiv (J (I → ℝ)) R g x = 0} = {x | mfderiv (J (I → ℝ)) R f x = 0} ∧
      (∀ x : {x : M // mfderiv (J (I → ℝ)) R f x = 0}, x ≠ q → g x.val = f x.val) ∧
      (∀ x : {x : M // mfderiv (J (I → ℝ)) R f x = 0},
        morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g x.val) 0 =
          morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x.val) 0) ∧
      HasIndexTwoCommonLevelSurgery (I := I) g (fun i : Bool => if i then q.val else p.val) (f p.val) := by
  obtain ⟨ε, _, g, hg, hCg, hGP, hGQ, hCritG, hOther, hHess, _, _, t, ht, hWidth, hSurgery⟩ :=
    exists_common_level_surgery_of_adjacent_index_two_pair_in_window f hf hCompact hFin hInj hMorse
      hDim hpq hAdjacent hpIndex hqIndex
  exact ⟨g, hg, hCg, hGP, hGQ, hCritG, hOther, hHess, t, ht, hWidth.trans_le (min_le_left _ _), hSurgery⟩

end

end Uniruledness.AbelianCover
