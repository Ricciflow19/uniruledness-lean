import Uniruledness.AbelianCover.MorseCriticalBandPSC

/-! Propagation of positive scalar curvature along a finite sequence of
regular bands and Morse surgeries of codimension at least three. -/

namespace Uniruledness.AbelianCover

open Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev Model (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

/-- Geometric data for a regular band or a single positive-codimension
Morse surgery between two specified levels. -/
inductive PSCAdmissibleLevelBand (f : M → ℝ) (d : ℕ) : ℝ → ℝ → Prop
  | regular {a b l u : ℝ}
    (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u)
    (compact : IsCompact (f ⁻¹' Icc l u))
    (regular : ∀ x, f x ∈ Icc l u → mfderiv (Model (I → ℝ)) (Model ℝ) f x ≠ 0) :
    PSCAdmissibleLevelBand f d a b
  | morse {c t l u r₀ : ℝ}
    {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hNeg : 0 < Module.finrank ℝ E) (hPos : 3 ≤ Module.finrank ℝ V)
    (rank : Module.finrank ℝ E + Module.finrank ℝ V = d + 1)
    (chart : OpenPartialHomeomorph M (E × V))
    (smooth : ContMDiffOn (Model (I → ℝ)) (Model (E × V)) ∞ chart chart.source)
    (smoothInv : ContMDiffOn (Model (E × V)) (Model (I → ℝ)) ∞ chart.symm chart.target)
    (height : ∀ x ∈ chart.source, f x = c + quadraticMorseFunction (chart x))
    (ha : c - t ∈ Ioo l u) (hb : c + t ∈ Ioo l u)
    (ht : 0 < t) (hr₀ : 0 < r₀) (room : t < r₀ ^ 2)
    (chartBall : ball (0 : E × V) r₀ ⊆ chart.target)
    (compact : IsCompact (f ⁻¹' Icc l u))
    (regular : ∀ x, f x ∈ Icc l u → x ≠ chart.symm 0 →
      mfderiv (Model (I → ℝ)) (Model ℝ) f x ≠ 0) :
    PSCAdmissibleLevelBand f d (c - t) (c + t)

variable [T2Space M] [SigmaCompactSpace M] {f : M → ℝ} {d : ℕ}

/-- Either of the admissible local transitions carries PSC to its
upper regular level. -/
theorem PSCAdmissibleLevelBand.transfer {a b : ℝ} (band : PSCAdmissibleLevelBand (I := I) f d a b)
    (hf : ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ f)
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) f b d) :
    A.HasPositiveScalarCurvature → B.HasPositiveScalarCurvature := by
  cases band with
  | regular ha hb hComp hRegular =>
    exact RegularLevelAtlas.psc_of_regularBand hf ha hb hComp hRegular A B
  | morse hNeg hPos hRank e he hei hHeight ha hb ht hr hRoom hChart hComp hReg =>
    exact RegularLevelAtlas.psc_of_morseBand hf A B hNeg hPos hRank e he hei hHeight
      ha hb ht hr hRoom hChart hComp hReg

/-- Positive scalar curvature propagates along any finite sequence of
regular and admissible Morse bands in the same height function. -/
theorem psc_of_finite_admissibleLevelBands (hf : ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ f)
    {N : ℕ} (height : Fin (N + 1) → ℝ)
    (atlas : ∀ i, RegularLevelAtlas (I := I) f (height i) d)
    (band : ∀ i : Fin N, PSCAdmissibleLevelBand (I := I) f d (height i.castSucc) (height i.succ))
    (initial : (atlas 0).HasPositiveScalarCurvature) :
    (atlas (Fin.last N)).HasPositiveScalarCurvature := by
  have hp (i : Fin (N + 1)) : (atlas i).HasPositiveScalarCurvature :=
    Fin.induction initial (fun j h => (band j).transfer hf (atlas j.castSucc) (atlas j.succ) h) i
  exact hp (Fin.last N)

end

end Uniruledness.AbelianCover
