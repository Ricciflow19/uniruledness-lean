import Uniruledness.AbelianCover.ProperMorseReorderingByIndex
import Uniruledness.AbelianCover.FiniteAdjacentInversionSorting

/-! Successive adjacent exchanges arrange a finite proper
Morse height by index while preserving the Hessians and
the height outside a compact set. -/

namespace Uniruledness.AbelianCover

open Function Module Set
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M]

private abbrev Model (I : Type) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

/-- The number of negative eigenvalues of the centered
Morse Hessian. The symmetric Taylor matrix is a positive
multiple of the Hessian at the chart center. -/
def morseCriticalIndex (f : M → ℝ) (p : M) : ℕ :=
  let H := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p) 0
  if h : H.IsSymm then Nat.card {i : I // morseNegativeEigenvalue H h i} else 0

theorem morseCriticalIndex_eq_finrank (f : M → ℝ) (p : M)
    (h : (morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p) 0).IsSymm) :
    morseCriticalIndex (I := I) f p = finrank ℝ (EuclideanSpace ℝ {i : I // morseNegativeEigenvalue
      (morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p) 0) h i}) := by
  classical
  unfold morseCriticalIndex
  rw [dite_eq_left h, finrank_euclideanSpace, Nat.card_eq_fintype_card]

theorem morseCriticalIndex_eq_of_hessian_eq {f g : M → ℝ} {p : M}
    (h : morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g p) 0 =
      morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0) :
    morseCriticalIndex (I := I) g p = morseCriticalIndex (I := I) f p := by
  have he : morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) g p) 0 =
      morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p) 0 := by
    rw [morseTaylorMatrix_zero, morseTaylorMatrix_zero, h]
  unfold morseCriticalIndex
  rw [he]

variable [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

set_option maxHeartbeats 13500000 in
set_option maxRecDepth 1600 in
/-- A proper Morse height with finitely many critical points
and distinct critical heights admits a compactly supported
modification ordering its critical values by index. The
critical set and its Hessians are preserved. -/
theorem exists_properMorse_critical_values_ordered_by_index
    (f : M → ℝ) (hf : ContMDiff (Model I) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (Model I) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (Model I) R f p = 0})
    (hNondegenerate : ∀ p, mfderiv (Model I) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0).det) :
    ∃ g : M → ℝ, ContMDiff (Model I) R ∞ g ∧ (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧
      (∃ K : Set M, IsCompact K ∧ EqOn g f Kᶜ) ∧
      {p | mfderiv (Model I) R g p = 0} = {p | mfderiv (Model I) R f p = 0} ∧
      InjOn g {p | mfderiv (Model I) R g p = 0} ∧
      (∀ p, mfderiv (Model I) R f p = 0 →
        morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g p) 0 =
          morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0) ∧
      ∀ p q, mfderiv (Model I) R g p = 0 → mfderiv (Model I) R g q = 0 → g p < g q →
        morseCriticalIndex (I := I) g p ≤ morseCriticalIndex (I := I) g q := by
  classical
  let crit (g : M → ℝ) := {p | mfderiv (Model I) R g p = 0}
  let C := ↥(crit f)
  let : Fintype C := hFinite.fintype
  let A := {g : M → ℝ // ContMDiff (Model I) R ∞ g ∧ (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧
    (∃ K : Set M, IsCompact K ∧ EqOn g f Kᶜ) ∧ crit g = crit f ∧ InjOn g (crit g) ∧
    ∀ p ∈ crit f, morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g p) 0 =
      morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0}
  let a₀ : A := ⟨f, hf, hCompact, ⟨∅, isCompact_empty, fun _ _ => rfl⟩, rfl, hDistinct, fun _ _ => rfl⟩
  let height (g : A) (p : C) := g.val p.val
  let indices (p : C) := morseCriticalIndex (I := I) f p.val
  have hSwap (a : A) (p q : C) (hpq : height a p < height a q)
      (hInv : indices q < indices p)
      (hAdj : ∀ x, ¬ (height a p < height a x ∧ height a x < height a q)) :
      ∃ a', ∀ x y, height a' x < height a' y ↔
        (x = q ∧ y = p) ∨ ((x, y) ≠ (p, q) ∧ height a x < height a y) := by
    let g := a.val
    obtain ⟨hg, hCompactG, ⟨K, hK, hOff⟩, hCrit, hDistinctG, hHessian⟩ := a.property
    have hFiniteG : (crit g).Finite := hCrit.symm ▸ hFinite
    have hNondegenerateG (x : M) (hx : x ∈ crit g) :
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g x) 0).det := by
      have hx' : x ∈ crit f := hCrit ▸ hx
      rw [hHessian x hx']
      exact hNondegenerate x hx'
    let toCritG (z : C) : ↥(crit g) := ⟨z.val, hCrit.symm ▸ z.property⟩
    let p' := toCritG p
    let q' := toCritG q
    have hAdjG (x : ↥(crit g)) : g x.val ∉ Ioo (g p.val) (g q.val) :=
      hAdj ⟨x.val, hCrit ▸ x.property⟩
    obtain ⟨hH, hReorder⟩ := exists_properMorse_reorder_adjacent_critical_values_of_index g hg hCompactG
      hFiniteG hDistinctG hNondegenerateG
    have hEqIndex (x : C) : morseCriticalIndex (I := I) g x.val = indices x :=
      morseCriticalIndex_eq_of_hessian_eq (hHessian x.val x.property)
    have hRank : finrank ℝ (EuclideanSpace ℝ {i : I // morseNegativeEigenvalue
        (morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) g q.val) 0) (hH q') i}) ≤
      finrank ℝ (EuclideanSpace ℝ {i : I // morseNegativeEigenvalue
        (morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) g p.val) 0) (hH p') i}) := by
      rw [← morseCriticalIndex_eq_finrank g _ (hH q'), ← morseCriticalIndex_eq_finrank g _ (hH p'),
        hEqIndex q, hEqIndex p]
      exact hInv.le
    obtain ⟨ε, hε, hMove⟩ := hReorder p' q' hpq hAdjG hRank
    have hOnly (x : M) (hx : x ∈ crit g) (hIn : g x ∈ Icc (g p.val) (g q.val)) :
        x = p.val ∨ x = q.val := by
      rcases hIn.1.eq_or_lt with he | he
      · exact Or.inl (hDistinctG hx p'.property he.symm)
      rcases hIn.2.eq_or_lt with hq | hq
      · exact Or.inr (hDistinctG hx q'.property hq)
      exact (hAdjG ⟨x, hx⟩ ⟨he, hq⟩).elim
    obtain ⟨η, hη, hBand⟩ := exists_wider_band_with_two_critical_points g hFiniteG hpq hOnly hε
    let b := g p.val - η / 2
    have hb : b ∈ Ioo (g p.val - ε) (g p.val) := by
      dsimp [b]
      constructor <;> linarith [hη.1, hη.2]
    obtain ⟨j, hj, hCompactJ, _, hJQ, ⟨L, _, hL, hJOff⟩, hCritJ, hOther, hHessianJ, hDistinctJ⟩ :=
      hMove b hb
    have hCompactOff : ∃ T : Set M, IsCompact T ∧ EqOn j f Tᶜ := by
      refine ⟨K ∪ L, hK.union hL, fun x hx => ?_⟩
      exact (hJOff (fun hxL => hx (Or.inr hxL))).trans (hOff (fun hxK => hx (Or.inl hxK)))
    have hEqCrit : crit j = crit f := hCritJ.trans hCrit
    let a' : A := ⟨j, hj, hCompactJ, hCompactOff, hEqCrit, hDistinctJ, fun x hx =>
      (hHessianJ (toCritG ⟨x, hx⟩)).trans (hHessian x hx)⟩
    refine ⟨a', fun x y => ?_⟩
    have hHeightInj : Injective (height a) := fun x y he =>
      Subtype.ext (hDistinctG (toCritG x).property (toCritG y).property he)
    have hHeightFixed (x : C) (hx : x ≠ q) : height a' x = height a x :=
      hOther (toCritG x) (fun he => hx (Subtype.ext (congrArg (fun z : ↥(crit g) => z.val) he)))
    have hNew : height a' q < height a p := hJQ.trans_lt hb.2
    have hBefore (x : C) (hx : height a x < height a p) : height a x < height a' q := by
      rw [show height a' q = b from hJQ]
      have hLow : g x.val < g p.val - η := by
        by_contra! h
        have hX : x.val ∈ crit g := hCrit.symm ▸ x.property
        rcases hBand x.val hX ⟨h, hx.le.trans (hpq.le.trans (le_add_of_nonneg_right hη.1.le))⟩ with he | he
        · exact hx.ne (congrArg g he)
        · have hpq' : g p.val < g q.val := hpq
          exact hx.not_ge (show g p.val ≤ g x.val from hpq'.le.trans_eq (congrArg g he).symm)
      dsimp [b]
      linarith [hη.1]
    exact order_iff_of_lowering_adjacent_value hHeightInj hpq hAdj hHeightFixed hNew hBefore x y
  obtain ⟨a, hOrder⟩ := exists_nondecreasing_label_order_of_adjacent_swaps indices height a₀ hSwap
  obtain ⟨hg, hCompactG, hOff, hCrit, hDistinctG, hHessian⟩ := a.property
  refine ⟨a.val, hg, hCompactG, hOff, hCrit, hDistinctG, hHessian, fun p q hp hq hpq => ?_⟩
  have hp' : p ∈ crit f := hCrit ▸ hp
  have hq' : q ∈ crit f := hCrit ▸ hq
  rw [morseCriticalIndex_eq_of_hessian_eq (hHessian p hp'), morseCriticalIndex_eq_of_hessian_eq (hHessian q hq')]
  exact hOrder ⟨p, hp'⟩ ⟨q, hq'⟩ hpq

end

end Uniruledness.AbelianCover
