import Uniruledness.AbelianCover.CoordinateGeodesicBentMetric

/-! Positive scalar curvature and compatibility persist on open collars. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev V := I → ℝ
private abbrev Collar := PUnit.{1} ⊕ I → ℝ

/-- Positive definiteness and positive scalar curvature persist near
a point where the coefficient matrix is smooth and symmetric. -/
theorem positiveSmoothCoordinateMetricAt_eventually
    (g : V (I := I) → Matrix I I ℝ) (x : V (I := I))
    (h : positiveSmoothCoordinateMetricAt g x) (hSymm : ∀ᶠ y in 𝓝 x, (g y).IsHermitian)
    (hReg : ∀ᶠ y in 𝓝 x, ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) y) :
    ∀ᶠ y in 𝓝 x, positiveSmoothCoordinateMetricAt g y := by
  obtain ⟨hPD, hSmooth, hScalar⟩ := h
  have hPos := matrixPosDef_eventually_of_contDiffAt_zero g x
    (fun i j => (hSmooth i j).of_le (by simp)) hSymm hPD
  have hContinuous := coordinateScalarCurvature_continuousAt_of_contDiffAt g x
    (fun i j => (hSmooth i j).of_le (by simp)) ((Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit)
  have hSc := hContinuous.eventually (isOpen_Ioi.eventually_mem
    (show coordinateScalarCurvature g (coordinateChristoffel g) x ∈ Ioi (0 : ℝ) from hScalar))
  filter_upwards [hPos, hReg, hSc] with y hPy hRy hSy
  exact ⟨hPy, hRy, hSy⟩

/-- The PSC metric locus with smooth symmetric coefficients on a
neighborhood is open. -/
theorem isOpen_positiveSmoothCoordinateMetricAt_with_neighborhood (g : V (I := I) → Matrix I I ℝ) :
    IsOpen {x | positiveSmoothCoordinateMetricAt g x ∧
      ∀ᶠ y in 𝓝 x, (g y).IsHermitian ∧ ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) y} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  exact (positiveSmoothCoordinateMetricAt_eventually g x hx.1
    (hx.2.mono fun _ h => h.1) (hx.2.mono fun _ h => h.2)).and hx.2.eventually_nhds

/-- PSC on a compact interval of the axis gives a single open slice
neighborhood on which the whole interval has positive scalar curvature. -/
theorem exists_open_coordinateCollar_positive_neighborhood
    (g : Collar (I := I) → Matrix (PUnit.{1} ⊕ I) (PUnit.{1} ⊕ I) ℝ)
    (z₀ : V (I := I)) {K : Set ℝ} (hK : IsCompact K)
    (h : ∀ s ∈ K, positiveSmoothCoordinateMetricAt g (collarCoordinatePoint s z₀) ∧
      ∀ᶠ y in 𝓝 (collarCoordinatePoint s z₀), (g y).IsHermitian ∧ ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) y) :
    ∃ (W : Set ℝ) (U : Set (V (I := I))), IsOpen W ∧ IsOpen U ∧ K ⊆ W ∧ z₀ ∈ U ∧
      ∀ s ∈ W, ∀ z ∈ U, positiveSmoothCoordinateMetricAt g (collarCoordinatePoint s z) := by
  let Z (p : ℝ × V (I := I)) := collarCoordinatePoint p.1 p.2
  let P := {x | positiveSmoothCoordinateMetricAt g x ∧
    ∀ᶠ y in 𝓝 x, (g y).IsHermitian ∧ ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) y}
  have hZ : Continuous Z := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact continuous_fst
    | inr i => exact (continuous_apply i).comp continuous_snd
  have hOpen : IsOpen (Z ⁻¹' P) := (isOpen_positiveSmoothCoordinateMetricAt_with_neighborhood g).preimage hZ
  have hSub : K ×ˢ ({z₀} : Set (V (I := I))) ⊆ Z ⁻¹' P := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    have hz' : z = z₀ := mem_singleton_iff.mp hz
    subst z
    exact h s hs
  obtain ⟨W, U, hW, hU, hKW, hZU, hWU⟩ := generalized_tube_lemma hK isCompact_singleton hOpen hSub
  refine ⟨W, U, hW, hU, hKW, hZU (mem_singleton z₀), fun s hs z hz => ?_⟩
  have hMem : (s, z) ∈ W ×ˢ U := ⟨hs, hz⟩
  exact (hWU hMem).1

end

end Uniruledness.AbelianCover
