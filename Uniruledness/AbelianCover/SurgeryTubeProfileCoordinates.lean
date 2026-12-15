import Uniruledness.AbelianCover.SurgeryTubeReparametrization

/-! Align a complete bending profile with the radii of the handle overlap. -/

namespace Uniruledness.AbelianCover

open Metric Set
open scoped ContDiff Manifold

noncomputable section

variable {P V M E F H K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace M]
  [ChartedSpace H P] [ChartedSpace K M]

/-- For a profile with its inner product at `s < -T` and its outer
radial shift at `s > S`, the logarithmic handle annulus `(1, 2)` lies
in the inner product. The exterior chart overlaps the old geodesic
radius in a nonempty strip entirely below the upper profile bound. -/
theorem exists_surgeryTube_profileCoordinates_withRadius
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (tube : OpenPartialHomeomorph (P × V) M) {S T rS R : ℝ}
    (hS : 0 < S) (hT : 0 < T) (hrS : 0 < rS) (hR : rS + S / 2 < R)
    (hTube : tube.source = univ ×ˢ ball (0 : V) R)
    (hSmooth : ContMDiffOn (I.prod (𝓘(ℝ, V))) J ∞ tube tube.source)
    (hInverse : ContMDiffOn J (I.prod (𝓘(ℝ, V))) ∞ tube.symm tube.target) :
    let d := rS - S - (T + 2)
    let R' := Real.exp (R - d)
    let a := Real.exp 1
    let b := Real.exp 2
    let δ := Real.exp (3 / 2)
    let l := Real.exp (T + 2 + S)
    let u := Real.exp (T + 2 + S + S / 2)
    1 < a ∧ a < δ ∧ δ < b ∧ b < l ∧ l < u ∧ u < R' ∧
    ∃ tube' : OpenPartialHomeomorph (P × V) M,
      tube'.source = univ ×ˢ ball (0 : V) R' ∧ tube'.target = tube.target ∧
      Nonempty (FramedTubeRadiusProfile tube tube') ∧
      ContMDiffOn (I.prod (𝓘(ℝ, V))) J ∞ tube' tube'.source ∧
      ContMDiffOn J (I.prod (𝓘(ℝ, V))) ∞ tube'.symm tube'.target ∧
      (∀ t ∈ Ioo (Real.log a) (Real.log b), t - (T + 2) < -T) ∧
      (∀ t ∈ Ioo (Real.log a) (Real.log u), t - (T + 2) < 2 * S) ∧
      ∀ t ∈ Ioo (Real.log l) (Real.log u),
        t - (T + 2) ∈ Ioo S (2 * S) ∧
        ∀ p v, ‖v‖ = 1 → tube' (p, Real.exp t • v) = tube (p, (t + d) • v) := by
  let d := rS - S - (T + 2)
  have hε : 0 < rS / 2 := half_pos hrS
  have hεR : 2 * (rS / 2) ≤ R := by linarith
  obtain ⟨_, tube', _, _, _, hSource, hTarget, hRadial, hSm, hInv, _, hOuter⟩ :=
    exists_surgeryTube_reparametrized_withRadius I J tube hε hεR d hTube hSmooth hInverse
  refine ⟨Real.one_lt_exp_iff.mpr (by norm_num), Real.exp_lt_exp.mpr (by norm_num),
    Real.exp_lt_exp.mpr (by norm_num), Real.exp_lt_exp.mpr (by linarith),
    Real.exp_lt_exp.mpr (by linarith), Real.exp_lt_exp.mpr (by linarith),
    tube', hSource, hTarget, hRadial, hSm, hInv, ?_, ?_, ?_⟩
  · intro t ht
    rw [Real.log_exp, Real.log_exp] at ht
    linarith [ht.2]
  · intro t ht
    rw [Real.log_exp, Real.log_exp] at ht
    linarith [ht.2]
  · intro t ht
    rw [Real.log_exp, Real.log_exp] at ht
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, fun p v hv => hOuter p t v ?_ hv⟩
    dsimp [d]
    linarith [ht.1]

/-- For a profile with its inner product at `s < -T` and its outer
radial shift at `s > S`, the logarithmic handle annulus `(1, 2)` lies
in the inner product. The exterior chart overlaps the old geodesic
radius in a nonempty strip entirely below the upper profile bound. -/
theorem exists_surgeryTube_profileCoordinates
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (tube : OpenPartialHomeomorph (P × V) M) {S T rS R : ℝ}
    (hS : 0 < S) (hT : 0 < T) (hrS : 0 < rS) (hR : rS + S / 2 < R)
    (hTube : tube.source = univ ×ˢ ball (0 : V) R)
    (hSmooth : ContMDiffOn (I.prod (𝓘(ℝ, V))) J ∞ tube tube.source)
    (hInverse : ContMDiffOn J (I.prod (𝓘(ℝ, V))) ∞ tube.symm tube.target) :
    let d := rS - S - (T + 2)
    let R' := Real.exp (R - d)
    let a := Real.exp 1
    let b := Real.exp 2
    let δ := Real.exp (3 / 2)
    let l := Real.exp (T + 2 + S)
    let u := Real.exp (T + 2 + S + S / 2)
    1 < a ∧ a < δ ∧ δ < b ∧ b < l ∧ l < u ∧ u < R' ∧
    ∃ tube' : OpenPartialHomeomorph (P × V) M,
      tube'.source = univ ×ˢ ball (0 : V) R' ∧ tube'.target = tube.target ∧
      IsFramedTubeRadialReparametrization tube tube' ∧
      ContMDiffOn (I.prod (𝓘(ℝ, V))) J ∞ tube' tube'.source ∧
      ContMDiffOn J (I.prod (𝓘(ℝ, V))) ∞ tube'.symm tube'.target ∧
      (∀ t ∈ Ioo (Real.log a) (Real.log b), t - (T + 2) < -T) ∧
      (∀ t ∈ Ioo (Real.log a) (Real.log u), t - (T + 2) < 2 * S) ∧
      ∀ t ∈ Ioo (Real.log l) (Real.log u),
        t - (T + 2) ∈ Ioo S (2 * S) ∧
        ∀ p v, ‖v‖ = 1 → tube' (p, Real.exp t • v) = tube (p, (t + d) • v) := by
  obtain ⟨ha, haδ, hδb, hbl, hlu, huR, tube', hSrc, hTgt, ⟨A⟩, hSm, hInv, hInner, hUpper, hOuter⟩ :=
    exists_surgeryTube_profileCoordinates_withRadius I J tube hS hT hrS hR hTube hSmooth hInverse
  exact ⟨ha, haδ, hδb, hbl, hlu, huR, tube', hSrc, hTgt, A.isRadialReparametrization,
    hSm, hInv, hInner, hUpper, hOuter⟩

end

end Uniruledness.AbelianCover
