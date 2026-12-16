import Uniruledness.AbelianCover.FiniteMorseBandGradientFlow
import Uniruledness.AbelianCover.FiniteMorseFlowConnectionElimination
import Uniruledness.AbelianCover.ProperMorseCriticalValuesOrderedByIndex

/-! A proper Morse height admits a compactly supported
flow that exactly matches quadratic coordinates near
every critical point. -/

namespace Uniruledness.AbelianCover

open Bundle Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

/-- A common compactly supported gradient-like flow for a
proper Morse height can be prescribed in its quadratic
charts and made strictly increasing on the regular points
of any specified compact band. -/
theorem exists_compactGradientLikeFlow_matching_proper_morse_charts
    (f : M → ℝ) (hf : ContMDiff (J I) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J I) R f p = 0}.Finite)
    {D E : {p : M // mfderiv (J I) R f p = 0} → Type}
    [∀ p, NormedAddCommGroup (D p)] [∀ p, InnerProductSpace ℝ (D p)] [∀ p, FiniteDimensional ℝ (D p)]
    [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℝ (E p)] [∀ p, FiniteDimensional ℝ (E p)]
    (c : ∀ p, OpenPartialHomeomorph M (D p × E p))
    (hc : ∀ p, ContMDiffOn (J I) 𝓘(ℝ, D p × E p) ∞ (c p) (c p).source)
    (hci : ∀ p, ContMDiffOn 𝓘(ℝ, D p × E p) (J I) ∞ (c p).symm (c p).target)
    (hpC : ∀ p, p.val ∈ (c p).source)
    (h₀ : ∀ p, c p p.val = 0)
    (hQ : ∀ p x, x ∈ (c p).source → f x = f p.val + quadraticMorseFunction (c p x))
    (a b : ℝ) :
    ∃ (A : CompactGradientLikeFlow (D := I → ℝ) f)
      (U : {p : M // mfderiv (J I) R f p = 0} → Set M),
      (∀ p, IsOpen (U p) ∧ p.val ∈ U p ∧ U p ⊆ (c p).source ∧
        ∀ x ∈ U p, A.field x = morseChartGradientField (c p) x) ∧
      ∀ x, f x ∈ Icc a b → mfderiv (J I) R f x ≠ 0 →
        (0 : ℝ) < mfderiv (J I) R f x (A.field x) := by
  let Crit := {p : M // mfderiv (J I) R f p = 0}
  let : Finite Crit := hFinite.to_subtype
  let H := f '' {x | mfderiv (J I) R f x = 0}
  have hH : H.Finite := hFinite.image f
  obtain ⟨l, hl⟩ := hH.bddBelow
  obtain ⟨u, hu⟩ := hH.bddAbove
  let l' := min a (l - 1)
  let u' := max b (u + 1)
  have hBand (p : Crit) : f p.val ∈ Ioo l' u' := by
    have hpH : f p.val ∈ H := ⟨p.val, p.property, rfl⟩
    exact ⟨(min_le_right _ _).trans_lt ((sub_lt_self _ zero_lt_one).trans_le (hl hpH)),
      ((hu hpH).trans_lt (lt_add_of_pos_right _ zero_lt_one)).trans_le (le_max_right _ _)⟩
  have hCrit (x : M) (_ : f x ∈ Icc (l' - 1) (u' + 1))
      (hx : mfderiv (J I) R f x = 0) : x ∈ range (Subtype.val : Crit → M) := ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨U, W, Φ, hU, hW, hΦ, hZero, hFlow, hAdd, hNonneg, hPos, _, hOff, hMatch, _⟩ :=
    exists_finiteMorseBand_gradientLikeFlow f hf (Subtype.val : Crit → M)
      Subtype.val_injective c hc hci hpC h₀ hQ (sub_lt_self _ zero_lt_one)
      (lt_add_of_pos_right _ zero_lt_one) hBand (hCompact (l' - 1) (u' + 1)) hCrit
  let K := f ⁻¹' Icc (l' - 1) (u' + 1)
  let A : CompactGradientLikeFlow (D := I → ℝ) f :=
    ⟨W, Φ, K, hCompact _ _, hOff, hW, hΦ, hZero, hFlow, hAdd, hNonneg⟩
  refine ⟨A, U, fun p => ⟨(hU p).1, (hU p).2.1, (hU p).2.2, hMatch p⟩, ?_⟩
  intro x hx hReg
  exact hPos x ⟨(min_le_left _ _).trans hx.1, hx.2.trans (le_max_left _ _)⟩
    (fun ⟨p, he⟩ => hReg (he ▸ p.property))

end

end Uniruledness.AbelianCover
