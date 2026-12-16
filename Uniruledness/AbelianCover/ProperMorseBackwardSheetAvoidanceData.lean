import Uniruledness.AbelianCover.MorseBackwardSheetsInOpenManifold
import Uniruledness.AbelianCover.FiniteMorseBandGradientFlow
import Uniruledness.AbelianCover.ProperMorseCriticalValuesOrderedByIndex

/-! A proper Morse height has one flow whose backward
critical sheets have smooth parametrizations of the
expected dimension on any open region. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 9300000 in
/-- A common gradient-like flow for a proper Morse height
is strictly increasing off the critical set in the given
band. In each open submanifold, a backward critical sheet
is covered by countably many smooth parametrizations of
dimension equal to the complement of the Morse index. -/
theorem exists_properMorse_gradientFlow_with_countable_backward_sheets
    (f : M → ℝ) (hf : ContMDiff (Model I) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (Model I) R f p = 0}.Finite)
    (hMorse : ∀ p, mfderiv (Model I) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0).det)
    (l u : ℝ) :
    ∃ (W : ∀ x : M, TangentSpace (Model I) x) (Φ : M × ℝ → M),
      ContMDiff (Model I) ((Model I).prod (Model I)) ∞ (fun x => TotalSpace.mk' (I → ℝ) x (W x)) ∧
      ContMDiff ((Model I).prod R) (Model I) ∞ Φ ∧
      (∀ x, Φ (x, 0) = x) ∧ (∀ x, IsMIntegralCurve (I := Model I) (fun t => Φ (x, t)) W) ∧
      (∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t)) ∧
      (∀ x, (0 : ℝ) ≤ mfderiv (Model I) R f x (W x)) ∧
      (∀ x, f x ∈ Icc l u → mfderiv (Model I) R f x ≠ 0 → (0 : ℝ) < mfderiv (Model I) R f x (W x)) ∧
      ∀ p, mfderiv (Model I) R f p = 0 → ∀ G : Opens M,
        ∃ n : ℕ, morseCriticalIndex (I := I) f p + n = Fintype.card I ∧
          let E := EuclideanSpace ℝ (Fin n)
          ∃ (B : ℕ → Opens E) (j : ∀ m, B m → G),
            (∀ m, ContMDiff 𝓘(ℝ, E) (Model I) ∞ (j m)) ∧
            {x : G | Tendsto (fun t => Φ (x.val, t)) atBot (𝓝 p)} = ⋃ m, range (j m) := by
  classical
  let Crit := {p : M // mfderiv (Model I) R f p = 0}
  let H (p : Crit) := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p.val) 0
  letI : Finite Crit := hFinite.to_subtype
  have hCharts (p : Crit) :
      ∃ hH : (H p).IsSymm,
        ∃ c : OpenPartialHomeomorph M
            (EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H p) hH i} ×
              EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H p) hH i}),
          p.val ∈ c.source ∧ c p.val = 0 ∧
          ContMDiffOn (Model I) 𝓘(ℝ, _) ∞ c c.source ∧
          ContMDiffOn 𝓘(ℝ, _) (Model I) ∞ c.symm c.target ∧
          ∀ y ∈ c.source, f y = f p.val + quadraticMorseFunction (c y) :=
    exists_manifoldSmoothMorseNormalForm_with_signature f p.val hf p.property
      (hMorse p.val p.property)
  choose hH c hpC h₀ hc hci hQ using hCharts
  let E (p : Crit) := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H p) (hH p) i}
  let V (p : Crit) := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H p) (hH p) i}
  let k (p : Crit) : OpenPartialHomeomorph M (E p × V p) := c p
  let heights := f '' {x : M | mfderiv (Model I) R f x = 0}
  have hHeights : heights.Finite := hFinite.image f
  obtain ⟨l₀, hl₀⟩ := hHeights.bddBelow
  obtain ⟨u₀, hu₀⟩ := hHeights.bddAbove
  let l' := min l (l₀ - 1)
  let u' := max u (u₀ + 1)
  have hBand (p : Crit) : f p.val ∈ Ioo l' u' := by
    have hpH : f p.val ∈ heights := ⟨p.val, p.property, rfl⟩
    refine ⟨(min_le_right _ _).trans_lt ((sub_lt_self _ zero_lt_one).trans_le (hl₀ hpH)),
      ((hu₀ hpH).trans_lt (lt_add_of_pos_right _ zero_lt_one)).trans_le (le_max_right _ _)⟩
  have hCrit (x : M) (_ : f x ∈ Icc (l' - 1) (u' + 1))
      (hx : mfderiv (Model I) R f x = 0) : x ∈ range (Subtype.val : Crit → M) := ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨U, W, Φ, hU, hW, hΦ, hZero, hFlow, hAdd, hNonneg, hPos, _, _, _, hModel⟩ :=
    exists_finiteMorseBand_gradientLikeFlow f hf (Subtype.val : Crit → M)
      Subtype.val_injective k hc hci hpC h₀ hQ (sub_lt_self _ zero_lt_one)
      (lt_add_of_pos_right _ zero_lt_one) hBand (hCompact (l' - 1) (u' + 1)) hCrit
  refine ⟨W, Φ, hW, hΦ, hZero, hFlow, hAdd, hNonneg, ?_, ?_⟩
  · intro x hx hReg
    apply hPos x ⟨(min_le_left _ _).trans hx.1, hx.2.trans (le_max_left _ _)⟩
    rintro ⟨p, rfl⟩
    exact hReg p.property
  · intro p hp G
    let x : Crit := ⟨p, hp⟩
    refine ⟨finrank ℝ (V x), ?_, ?_⟩
    · rw [morseCriticalIndex_eq_finrank f p (hH x)]
      change finrank ℝ (E x) + finrank ℝ (V x) = _
      simp only [E, V, finrank_euclideanSpace, Fintype.card_subtype_compl]
      exact Nat.add_sub_of_le (Fintype.card_subtype_le (morseNegativeEigenvalue (H x) (hH x)))
    · exact exists_euclidean_open_cover_of_morse_backward_sheet (k x) (h₀ x)
        (hci x) Φ hΦ hZero hAdd (hU x).1 (hU x).2.1 (hU x).2.2 (hModel x) G

end

end Uniruledness.AbelianCover
