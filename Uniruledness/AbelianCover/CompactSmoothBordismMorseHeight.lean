import Uniruledness.AbelianCover.SmoothHalfSpaceCollarCylindricalEnd
import Uniruledness.AbelianCover.TwoEndedMorseHeightLevelCollars
import Mathlib.Geometry.Manifold.Metrizable

/-! A compact manifold with two smooth boundary collars admits a
proper Morse height on its interior with full end-level collars. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V (d : ℕ) := Fin d → ℝ
private abbrev J (d : ℕ) := 𝓘(ℝ, V d)
private abbrev R := 𝓘(ℝ, ℝ)
private abbrev A (d : ℕ) := 𝓡∂ (d + 1)
private abbrev HalfLine := EuclideanHalfSpace 1
private abbrev H₁ := 𝓡∂ 1
private abbrev Interior (d : ℕ) (W : Type) [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (d + 1)) W] [IsManifold (A d) ∞ W] :=
  manifoldInteriorOpen (A d) (M := W)

variable {d : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (d + 1)) W]
  [IsManifold (A d) ∞ W] [CompactSpace W] [T2Space W]
variable {E H P E' H' P' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace P] [ChartedSpace H P]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] [TopologicalSpace P'] [ChartedSpace H' P']
variable {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  [BoundarylessManifold I P] [BoundarylessManifold I' P'] [CompactSpace P] [CompactSpace P']
  {S T : Opens HalfLine} {U V' : Opens W}

set_option maxHeartbeats 6900000 in
/-- A compact smooth manifold whose boundary is covered by two
disjoint smooth collar zero slices admits an interior Morse height.
Its bands are compact, its critical values are distinct, and
complete regular end levels carry the prescribed cross-sections. -/
theorem exists_morse_height_of_compact_smooth_bordism_collars
    (C : (P × S) ≃ₘ^∞⟮I.prod H₁, A d⟯ U) (hS : (0 : HalfLine) ∈ S)
    (D : (P' × T) ≃ₘ^∞⟮I'.prod H₁, A d⟯ V') (hT : (0 : HalfLine) ∈ T)
    (hDisj : Disjoint (U : Set W) V')
    (hCover : (A d).boundary W ⊆ smoothHalfSpaceCollarStrip C {0} ∪ smoothHalfSpaceCollarStrip D {0}) :
    letI := halfSpaceInteriorRealChartedSpace (d := d) (W := W)
    ∃ (f : Interior d W → ℝ) (a b : ℝ), ContMDiff (J (d + 1)) R ∞ f ∧ a < b ∧
      (∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u)) ∧
      Nonempty (HeightProductCollar (J (d + 1)) I (P := P) f a) ∧
      Nonempty (HeightProductCollar (J (d + 1)) I' (P := P') f b) ∧
      {x | mfderiv (J (d + 1)) R f x = 0}.Finite ∧
      InjOn f {x | mfderiv (J (d + 1)) R f x = 0} ∧
      ∀ x, mfderiv (J (d + 1)) R f x = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin (d + 1)) f x) 0).det := by
  let X := Interior d W
  letI := halfSpaceInteriorRealChartedSpace (d := d) (W := W)
  letI := halfSpaceInteriorReal_isManifold (d := d) (W := W)
  letI : SecondCountableTopology (EuclideanHalfSpace (d + 1)) := (A d).secondCountableTopology
  letI : SecondCountableTopology W := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (d + 1)) W
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (V (d + 1)) X
  letI : SigmaCompactSpace X := inferInstance
  letI : MetrizableSpace X := Manifold.metrizableSpace (J (d + 1)) X
  obtain ⟨r, E₀, hr, hE₀, hTail₀⟩ := exists_properCylindricalEnd_of_smoothHalfSpaceCollar C hS
  obtain ⟨s, E₁, hs, hE₁, hTail₁⟩ := exists_properCylindricalEnd_of_smoothHalfSpaceCollar D hT
  have hDisj' : Disjoint (E₀.region : Set X) E₁.region :=
    Set.disjoint_left.mpr (fun x hx hy => Set.disjoint_left.mp hDisj (hE₀ hx) (hE₁ hy))
  have hCompact (t : ℝ) (ht : 0 < t) : IsCompact (E₀.openTail t ∪ E₁.openTail t)ᶜ := by
    let B₀ := smoothHalfSpaceCollarStrip C (Iio (r * Real.exp (-t)))
    let B₁ := smoothHalfSpaceCollarStrip D (Iio (s * Real.exp (-t)))
    let K := (B₀ ∪ B₁)ᶜ
    have hK : IsCompact K :=
      ((isOpen_smoothHalfSpaceCollarStrip C isOpen_Iio).union
        (isOpen_smoothHalfSpaceCollarStrip D isOpen_Iio)).isClosed_compl.isCompact
    have monotone_strip {Q : Type} [TopologicalSpace Q] [ChartedSpace H Q]
        {R₀ : Opens HalfLine} {R₁ : Opens W}
        (L : (Q × R₀) ≃ₘ^∞⟮I.prod H₁, A d⟯ R₁) {A₀ A₁ : Set ℝ} (h : A₀ ⊆ A₁) :
        smoothHalfSpaceCollarStrip L A₀ ⊆ smoothHalfSpaceCollarStrip L A₁ := by
      rintro _ ⟨x, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨L p, ⟨p, h hp, rfl⟩, rfl⟩
    have h₀ : smoothHalfSpaceCollarStrip C {0} ⊆ B₀ :=
      monotone_strip C (singleton_subset_iff.mpr (mul_pos hr (Real.exp_pos _)))
    have h₁ : smoothHalfSpaceCollarStrip D {0} ⊆ B₁ := by
      rintro _ ⟨x, ⟨p, hp, rfl⟩, rfl⟩
      have he : p.2.val.val 0 = 0 := hp
      have hp' : p.2.val.val 0 ∈ Iio (s * Real.exp (-t)) := by
        rw [he]
        exact mul_pos hs (Real.exp_pos _)
      exact ⟨D p, ⟨p, hp', rfl⟩, rfl⟩
    have hInside : K ⊆ (A d).interior W := by
      rw [← (A d).compl_boundary]
      exact compl_subset_compl.mpr (hCover.trans (union_subset_union h₀ h₁))
    rw [hTail₀ t ht, hTail₁ t ht, ← preimage_union, ← preimage_compl]
    exact isCompact_preimage_manifoldInterior (A d) hK hInside
  exact exists_proper_twoEnded_morse_height_with_level_collars E₀ E₁ hDisj' hCompact

end

end Uniruledness.AbelianCover
