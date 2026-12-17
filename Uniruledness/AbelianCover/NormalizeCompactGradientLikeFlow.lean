import Uniruledness.AbelianCover.CompactNondecreasingHeightField
import Uniruledness.AbelianCover.FiniteMorseFlowConnectionElimination
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A positive change of speed makes a gradient-like field have unit
height derivative on a prescribed compact regular set. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (J E) ∞ M] [T2Space M]

set_option maxHeartbeats 7300000 in
/-- Rescale a compactly supported gradient-like flow by a globally smooth
positive factor, achieving unit height speed on the specified compact set. -/
theorem exists_rescaled_gradientLikeFlow_unit_on_compact
    (f : M → ℝ) (hf : ContMDiff (J E) R ∞ f) (A : CompactGradientLikeFlow (D := E) f)
    {K : Set M} (hK : IsCompact K)
    (hPos : ∀ x ∈ K, (0 : ℝ) < mfderiv (J E) R f x (A.field x)) :
    ∃ (B : CompactGradientLikeFlow (D := E) f) (scale : M → ℝ),
      ContMDiff (J E) R ∞ scale ∧ (∀ x, 0 < scale x) ∧
      (∀ x, B.field x = scale x • A.field x) ∧
      ∀ x ∈ K, mfderiv (J E) R f x (B.field x) = (1 : ℝ) := by
  let s (x : M) : ℝ := mfderiv (J E) R f x (A.field x)
  have hs : ContMDiff (J E) R ∞ s := contMDiff_heightSlope_of_smooth_field f hf A.field A.smooth_field
  obtain ⟨δ, hδ, hBound⟩ := exists_positive_heightSlope_lowerBound_on_compact f hf A.field A.smooth_field hK hPos
  let θ (t : ℝ) := Real.smoothTransition ((t - δ / 2) / (δ / 2))
  have hθ : ContDiff ℝ ∞ θ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hθ₀ (t : ℝ) (ht : t ≤ δ / 2) : θ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (half_pos hδ).le)
  have hθ₁ (t : ℝ) (ht : δ ≤ t) : θ t = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (half_pos hδ)).mpr (by linarith))
  let μ (t : ℝ) := 1 - θ t + θ t * t⁻¹
  have hμ : ContDiff ℝ ∞ μ := by
    rw [← contDiffOn_univ]
    have hU : Iio (δ / 2) ∪ Ioi (0 : ℝ) = univ := eq_univ_of_forall fun t =>
      (lt_or_ge t (δ / 2)).imp id (fun h => (half_pos hδ).trans_le h)
    rw [← hU]
    apply ContDiffOn.union_of_isOpen _ _ isOpen_Iio isOpen_Ioi
    · exact (contDiffOn_const (c := (1 : ℝ))).congr (fun t ht => by simp [μ, hθ₀ t ht.le])
    · exact (contDiffOn_const.sub hθ.contDiffOn).add
        (hθ.contDiffOn.mul (contDiffOn_id.inv (fun _ ht => ht.ne')))
  have hμPos (t : ℝ) : 0 < μ t := by
    by_cases h : t ≤ δ / 2
    · simp [μ, hθ₀ t h]
    · have ht : 0 < t := (half_pos hδ).trans (lt_of_not_ge h)
      have hNonneg := Real.smoothTransition.nonneg ((t - δ / 2) / (δ / 2))
      have hLe := Real.smoothTransition.le_one ((t - δ / 2) / (δ / 2))
      by_cases hθz : θ t = 0
      · simp [μ, hθz]
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hLe)
          (mul_pos (lt_of_le_of_ne hNonneg (Ne.symm hθz)) (inv_pos.mpr ht))
  let scale := μ ∘ s
  let V (x : M) : TangentSpace (J E) x := scale x • A.field x
  have hscale : ContMDiff (J E) R ∞ scale := hμ.contMDiff.comp hs
  have hV : ContMDiff (J E) ((J E).prod (J E)) ∞ (fun x => TotalSpace.mk' E x (V x)) :=
    hscale.smul_section A.smooth_field
  have hOff (x : M) (hx : x ∉ A.support) : V x = 0 := by simp [V, A.zero_off_support x hx]
  have hSlope (x : M) : (mfderiv (J E) R f x (V x) : ℝ) = scale x * s x := by
    change (mfderiv (J E) R f x (scale x • A.field x) : ℝ) = _
    rw [map_smul]
    rfl
  have hNonneg (x : M) : (0 : ℝ) ≤ mfderiv (J E) R f x (V x) := by
    change (0 : ℝ) ≤ (show ℝ from mfderiv (J E) R f x (V x))
    rw [hSlope]
    exact mul_nonneg (hμPos (s x)).le (A.nonnegative_height x)
  obtain ⟨Φ, hΦ, hZero, hFlow, hAdd⟩ :=
    exists_smooth_manifoldFlow_of_compact_support V hV A.compact_support hOff
  let B : CompactGradientLikeFlow (D := E) f :=
    ⟨V, Φ, A.support, A.compact_support, hOff, hV, hΦ, hZero, hFlow, hAdd, hNonneg⟩
  refine ⟨B, scale, hscale, fun x => hμPos (s x), fun _ => rfl, ?_⟩
  intro x hx
  change (show ℝ from mfderiv (J E) R f x (V x)) = (1 : ℝ)
  rw [hSlope]
  change (1 - θ (s x) + θ (s x) * (s x)⁻¹) * s x = 1
  rw [hθ₁ _ (hBound x hx), sub_self, zero_add, one_mul, inv_mul_cancel₀ (hPos x hx).ne']

end

end Uniruledness.AbelianCover
