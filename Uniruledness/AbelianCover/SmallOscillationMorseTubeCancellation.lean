import Uniruledness.AbelianCover.QuantitativeMorseTubeCancellation
import Uniruledness.AbelianCover.SmoothMonotoneHeightReplacement

/-! A separable connecting tube admits cancellation when
its longitudinal oscillation is small relative to the
squared transverse radius. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E V D : Type*} {M : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev R := Model ℝ
private abbrev S := Model (ℝ × (E × V))

/-- An increasing replacement on the axis and a radial
cutoff remove the critical points of a separable tube under
one quantitative oscillation bound. Outside the prescribed
compact tube the height and its critical set are preserved. -/
theorem exists_cancel_separable_morse_tube_of_small_oscillation :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : M → ℝ), ContMDiff (Model D) R ∞ f →
      ∀ (T : OpenPartialHomeomorph (ℝ × (E × V)) M),
      ContMDiffOn (S (E := E) (V := V)) (Model D) ∞ T T.source →
      ContMDiffOn (Model D) (S (E := E) (V := V)) ∞ T.symm T.target →
      ∀ l u r : ℝ, l < u → 0 < r →
      Icc l u ×ˢ {w : E × V | morseTransverseRadiusSq w ≤ r} ⊆ T.source →
      ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h →
      (∀ z ∈ T.source, f (T z) = h z.1 + quadraticMorseFunction z.2) →
      h l < h u → 0 < deriv h l → 0 < deriv h u →
      ∀ lo hi : ℝ, hi - lo < r / C → (∀ t ∈ Icc l u, h t ∈ Icc lo hi) →
      let K := T '' (Icc l u ×ˢ {w : E × V | morseTransverseRadiusSq w ≤ r})
      ∃ g : M → ℝ, ContMDiff (Model D) R ∞ g ∧ EqOn g f Kᶜ ∧
        {x | mfderiv (Model D) R g x = 0} = {x | mfderiv (Model D) R f x = 0} \ K := by
  obtain ⟨C, hC, hCancel⟩ := exists_quantitative_separable_morse_tube_cancellation
    (E := E) (V := V) (D := D) (M := M)
  refine ⟨C, hC, ?_⟩
  intro f hf T hT hTi l u r hlu hr hDomain h hh hProfile hOrder hl hu lo hi hSize hRange
  obtain ⟨β, hβ, hβSupp, hβData⟩ :=
    exists_smooth_monotone_height_replacement hh hlu hOrder hl hu hRange
  exact hCancel f hf T hT hTi l u r hr hDomain h β hh hβ hProfile hβSupp
    (fun t ht => ⟨(hβData t ht).1.trans_lt hSize, (hβData t ht).2.ne'⟩)

end

end Uniruledness.AbelianCover
