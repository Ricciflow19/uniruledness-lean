import Uniruledness.AbelianCover.RoundStartMorseBandPSC
import Uniruledness.AbelianCover.SmoothMorseNormalForm

/-! The Morse index hypothesis for surgery, in terms of the Hessian. -/

namespace Uniruledness.AbelianCover

open Function Matrix Metric Set
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev Model (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)

/-- The critical Hessian is nondegenerate, with at least one negative
direction and at least three positive directions. The signs may be
read from half the Hessian, which is the quadratic Taylor matrix. -/
def HasAdmissiblePSCMorseHessian (f : M → ℝ) (p : M) : Prop :=
  let g := centeredMorseCoordinateFunction (I := I) f p
  let Q := morseTaylorMatrix g 0
  IsUnit (morseHessianMatrix g 0).det ∧
    ∃ hQ : Q.IsSymm,
      0 < Fintype.card {i // morseNegativeEigenvalue Q hQ i} ∧
      3 ≤ Fintype.card {i // ¬ morseNegativeEigenvalue Q hQ i}

set_option maxHeartbeats 5700000 in
/-- The analytic Morse lemma realizes the signature of the specified
Hessian in a chart suitable for surgery. -/
theorem HasAdmissiblePSCMorseHessian.toPSCMorseChart {f : M → ℝ} {p : M} {d : ℕ}
    (h : HasAdmissiblePSCMorseHessian (I := I) f p)
    (hf : ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ f)
    (hDim : Fintype.card I = d + 1)
    (hCrit : mfderiv (Model (I → ℝ)) (Model ℝ) f p = 0) :
    HasPSCMorseChart (I := I) f p d := by
  let Q := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p) 0
  obtain ⟨hNondegenerate, hQ, hNeg, hPos⟩ := h
  obtain ⟨_, e, hp, hZero, he, hei, hHeight⟩ :=
    exists_manifoldSmoothMorseNormalForm_with_signature f p hf hCrit hNondegenerate
  let negative := morseNegativeEigenvalue Q hQ
  let E := EuclideanSpace ℝ {i // negative i}
  let V := EuclideanSpace ℝ {i // ¬ negative i}
  let k := Module.finrank ℝ E
  let j := Module.finrank ℝ V
  have hk : k = Fintype.card {i // negative i} := finrank_euclideanSpace
  have hj : j = Fintype.card {i // ¬ negative i} := finrank_euclideanSpace
  have hRank : k + j = d + 1 := by
    rw [hk, hj, ← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl negative), hDim]
  let L₁ := (stdOrthonormalBasis ℝ E).repr
  let L₂ := (stdOrthonormalBasis ℝ V).repr
  let L := L₁.toContinuousLinearEquiv.prodCongr L₂.toContinuousLinearEquiv
  have hHeightL (z : E × V) : quadraticMorseFunction (L z) = quadraticMorseFunction z := by
    change ‖L₂ z.2‖ ^ 2 - ‖L₁ z.1‖ ^ 2 = ‖z.2‖ ^ 2 - ‖z.1‖ ^ 2
    rw [L₁.norm_map, L₂.norm_map]
  let e' := e.transHomeomorph L.toHomeomorph
  refine ⟨k, j, e', hk.symm ▸ hNeg, hj.symm ▸ hPos, hRank, hp, ?_, ?_, ?_, ?_⟩
  · change L (e p) = 0
    rw [hZero, map_zero]
  · exact L.contDiff.contMDiff.comp_contMDiffOn he
  · exact hei.comp L.symm.contDiff.contMDiff.contMDiffOn (fun _ hz => hz)
  · intro x hx
    change f x = f p + quadraticMorseFunction (L (e x))
    rw [hHeightL]
    exact hHeight x hx

variable [T2Space M] [SigmaCompactSpace M]

/-- For a compact height band, the numeric Hessian signature suffices
for PSC propagation. Critical values must be distinct in the band. -/
theorem psc_of_compact_morseHessianBand
    (f : M → ℝ) (hf : ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ f)
    {d : ℕ} (hDim : Fintype.card I = d + 1) {l u a b : ℝ}
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hDistinct : InjOn f {p | f p ∈ Icc l u ∧ mfderiv (Model (I → ℝ)) (Model ℝ) f p = 0})
    (hMorse : ∀ p, f p ∈ Icc l u → mfderiv (Model (I → ℝ)) (Model ℝ) f p = 0 →
      HasAdmissiblePSCMorseHessian (I := I) f p)
    (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u) (hab : a < b)
    (hRa : ∀ p, f p = a → mfderiv (Model (I → ℝ)) (Model ℝ) f p ≠ 0)
    (hRb : ∀ p, f p = b → mfderiv (Model (I → ℝ)) (Model ℝ) f p ≠ 0)
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) f b d) :
    A.HasPositiveScalarCurvature → B.HasPositiveScalarCurvature :=
  psc_of_compact_morseBand f hf hDim hK hDistinct
    (fun p hp hCrit => (hMorse p hp hCrit).toPSCMorseChart hf hDim hCrit)
    ha hb hab hRa hRb A B

end

end Uniruledness.AbelianCover
