import Uniruledness.AbelianCover.NormalizationSmoothCollarsThroughSurgery
import Uniruledness.AbelianCover.CompactSmoothBordismMorseHeight

/-! Construct the relative Morse height after the surgeries
which make the normalization inclusion two-connected. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev V (d : ℕ) := Fin d → ℝ
private abbrev J (d : ℕ) := 𝓘(ℝ, V d)
private abbrev Model (d : ℕ) := 𝓡∂ (d + 1)
private abbrev R := 𝓘(ℝ, ℝ)
private abbrev Interior (d : ℕ) (W : Type) [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (d + 1)) W] [IsManifold (Model d) ∞ W] :=
  manifoldInteriorOpen (Model d) (M := W)

variable {E H P E' H' Q : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace P] [ChartedSpace H P]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] [TopologicalSpace Q] [ChartedSpace H' Q]
variable {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  [BoundarylessManifold I P] [BoundarylessManifold I' Q] [CompactSpace P] [CompactSpace Q]

/-- For a compact manifold with a marked pair of boundary
components, a Morse height on the interior has full regular
end-level collars with the given cross-section types. -/
theorem SmoothBoundaryCollarPair.exists_bordism_morse_height
    {d : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (d + 1)) W]
    [IsManifold (Model d) ∞ W] [CompactSpace W] [T2Space W]
    (C : SmoothBoundaryCollarPair I I' (Model d) P Q W) :
    letI := halfSpaceInteriorRealChartedSpace (d := d) (W := W)
    ∃ (f : Interior d W → ℝ) (a b : ℝ), ContMDiff (J (d + 1)) R ∞ f ∧ a < b ∧
      (∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u)) ∧
      Nonempty (HeightProductCollar (J (d + 1)) I (P := P) f a) ∧
      Nonempty (HeightProductCollar (J (d + 1)) I' (P := Q) f b) ∧
      {x | mfderiv (J (d + 1)) R f x = 0}.Finite ∧
      InjOn f {x | mfderiv (J (d + 1)) R f x = 0} ∧
      ∀ x, mfderiv (J (d + 1)) R f x = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin (d + 1)) f x) 0).det := by
  letI : SigmaCompactSpace W := inferInstance
  letI : MetrizableSpace W := Manifold.metrizableSpace (Model d) W
  obtain ⟨C', hDisj, _, _⟩ := C.exists_disjoint_regions
  have hCover : (Model d).boundary W ⊆ smoothHalfSpaceCollarStrip C'.lower.identify {0} ∪
      smoothHalfSpaceCollarStrip C'.upper.identify {0} := by
    intro x hx
    rcases C'.covers hx with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl ⟨C'.lower.identify (p, ⟨0, C'.lower.zero_mem⟩),
        ⟨(p, ⟨0, C'.lower.zero_mem⟩), rfl, rfl⟩, rfl⟩
    · exact Or.inr ⟨C'.upper.identify (q, ⟨0, C'.upper.zero_mem⟩),
        ⟨(q, ⟨0, C'.upper.zero_mem⟩), rfl, rfl⟩, rfl⟩
  exact exists_morse_height_of_compact_smooth_bordism_collars C'.lower.identify C'.lower.zero_mem
    C'.upper.identify C'.upper.zero_mem hDisj hCover

/-- An oriented collared normalization bordism with two marked
smooth boundary collars admits interior surgeries making the
incoming inclusion two-connected, followed by a proper Morse
height with complete regular end-level collars. -/
theorem exists_normalization_twoConnected_bordism_morse_height
    {B : Type} [TopologicalSpace B] [CompactSpace B]
    (C : CollaredNormalizationCircleState B) (hOrient : PositiveJacobianAtlas (𝓡∂ 7) C.carrier)
    (A : SmoothBoundaryCollarPair I I' (𝓡∂ 7) P Q C.carrier) :
    ∃ C' : CollaredNormalizationSurgeryState B, Surjective C'.incomingSecondHomotopy ∧
      letI : ChartedSpace (EuclideanHalfSpace (6 + 1)) C'.carrier := C'.charted
      letI : IsManifold (Model 6) ∞ C'.carrier := C'.smooth
      letI := halfSpaceInteriorRealChartedSpace (d := 6) (W := C'.carrier)
      ∃ (f : Interior 6 C'.carrier → ℝ) (a b : ℝ), ContMDiff (J 7) R ∞ f ∧ a < b ∧
        (∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u)) ∧
        Nonempty (HeightProductCollar (J 7) I (P := P) f a) ∧
        Nonempty (HeightProductCollar (J 7) I' (P := Q) f b) ∧
        {x | mfderiv (J 7) R f x = 0}.Finite ∧ InjOn f {x | mfderiv (J 7) R f x = 0} ∧
        ∀ x, mfderiv (J 7) R f x = 0 →
          IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin 7) f x) 0).det := by
  obtain ⟨_, _, C', _, _, hSurj, _, A', _, _⟩ :=
    exists_normalization_twoConnected_bordism_with_smooth_boundary_collars C hOrient A
  letI : ChartedSpace (EuclideanHalfSpace (6 + 1)) C'.carrier := C'.charted
  letI : IsManifold (Model 6) ∞ C'.carrier := C'.smooth
  exact ⟨C', hSurj, A'.exists_bordism_morse_height (d := 6)⟩

end

end Uniruledness.AbelianCover
