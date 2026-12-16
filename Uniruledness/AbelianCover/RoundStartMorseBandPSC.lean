import Uniruledness.AbelianCover.CompactMorseBandPSC
import Uniruledness.AbelianCover.UnitSphereNativePSC

/-! A round regular level supplies the initial PSC metric for Morse
propagation through a compact band. -/

namespace Uniruledness.AbelianCover

open Bundle Metric Set
open scoped ContDiff Manifold

noncomputable section

variable {I M F : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {f : M → ℝ} {a : ℝ} {d : ℕ} [Fact (Module.finrank ℝ F = d + 1)]

private abbrev Sphere (F : Type) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Coord (d : ℕ) := Fin d → ℝ
private abbrev Model (d : ℕ) := 𝓘(ℝ, Coord d)

/-- A smooth round-sphere parametrization supplies a
native metric of positive scalar curvature. -/
theorem exists_positiveRiemannianMetric_of_roundSphere_diffeomorph
    {N : Type} [TopologicalSpace N] [ChartedSpace (Coord d) N] [IsManifold (Model d) ∞ N]
    (hd : 1 < d) (D : N ≃ₘ^∞⟮Model d, 𝓡 d⟯ Sphere F) :
    ∃ G : ContMDiffRiemannianMetric (Model d) ∞ (Coord d) (TangentSpace (M := N) (Model d)),
      ∀ x : N, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G x)
        ((chartAt (Coord d) x) x) := by
  let L := unitSphereRoundCoordinateBasis d
  let : ChartedSpace (Coord d) (Sphere F) := realLinearChartedSpace (M := Sphere F) L.symm
  let : IsManifold (Model d) ∞ (Sphere F) := realLinearChartedSpace_isManifold (M := Sphere F) (n := ∞) L.symm
  obtain ⟨G', hG'⟩ := unitSphere_exists_nativePSC (E := F) (n := d) hd
  let changeCharts : Sphere F ≃ₘ^∞⟮𝓡 d, Model d⟯ Sphere F :=
    { toEquiv := Equiv.refl _
      contMDiff_toFun := contMDiff_id_to_realLinearChartedSpace (M := Sphere F) L.symm
      contMDiff_invFun := contMDiff_id_from_realLinearChartedSpace (M := Sphere F) L.symm }
  let D' := D.trans changeCharts
  exact ⟨diffeomorphPullbackRiemannianMetric D' G',
    fun x => diffeomorphPullbackRiemannianMetric_positive D' G' x (hG' (D' x))⟩

/-- A regular level diffeomorphic to a sphere of dimension at least
two carries a smooth positive-scalar-curvature metric. -/
theorem RegularLevelAtlas.psc_of_roundSphere
    (A : RegularLevelAtlas (I := I) f a d) (hd : 1 < d) :
    letI := A.chartedSpace
    ({x // f x = a} ≃ₘ^∞⟮Model d, 𝓡 d⟯ Sphere F) → A.HasPositiveScalarCurvature := by
  let := A.chartedSpace
  let := A.isManifold
  intro D
  exact exists_positiveRiemannianMetric_of_roundSphere_diffeomorph hd D

variable [T2Space M] [SigmaCompactSpace M]

/-- A compact Morse band with admissible surgeries and a round lower
level equips the upper regular level with a PSC metric. -/
theorem psc_of_compact_morseBand_from_roundSphere
    (hf : ContMDiff 𝓘(ℝ, I → ℝ) 𝓘(ℝ, ℝ) ∞ f)
    (hDim : Fintype.card I = d + 1) (hd : 1 < d) {l u b : ℝ}
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hDistinct : InjOn f {p | f p ∈ Icc l u ∧ mfderiv 𝓘(ℝ, I → ℝ) 𝓘(ℝ, ℝ) f p = 0})
    (hMorse : ∀ p, f p ∈ Icc l u → mfderiv 𝓘(ℝ, I → ℝ) 𝓘(ℝ, ℝ) f p = 0 →
      HasPSCMorseChart (I := I) f p d)
    (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u) (hab : a < b)
    (hRa : ∀ p, f p = a → mfderiv 𝓘(ℝ, I → ℝ) 𝓘(ℝ, ℝ) f p ≠ 0)
    (hRb : ∀ p, f p = b → mfderiv 𝓘(ℝ, I → ℝ) 𝓘(ℝ, ℝ) f p ≠ 0)
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) f b d) :
    letI := A.chartedSpace
    ({x // f x = a} ≃ₘ^∞⟮Model d, 𝓡 d⟯ Sphere F) → B.HasPositiveScalarCurvature := by
  intro D
  exact psc_of_compact_morseBand f hf hDim hK hDistinct hMorse ha hb hab hRa hRb A B
    (A.psc_of_roundSphere hd D)

end

end Uniruledness.AbelianCover
