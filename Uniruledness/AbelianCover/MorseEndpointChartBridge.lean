import Uniruledness.AbelianCover.MorseEndpointParameterCoordinates

/-! The regular height chart and the compact endpoint
chart agree after the same height shear. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {V F D M : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev J := Model (ℝ × V)

set_option maxHeartbeats 4500000 in
/-- A separable endpoint chart and its regular height
chart match wherever the scalar radial parameter is
positive. This produces the germs needed for gluing. -/
theorem exists_morse_endpoint_parameter_and_regular_charts
    (f : M → ℝ) (c : OpenPartialHomeomorph M F)
    (hc : ContMDiffOn (Model D) (Model F) ∞ c c.source)
    (hci : ContMDiffOn (Model F) (Model D) ∞ c.symm c.target)
    (L : (ℝ × V) ≃L[ℝ] F) (P : OpenPartialHomeomorph ℝ ℝ)
    (hP : ContDiffOn ℝ ∞ P P.source) (hPi : ContDiffOn ℝ ∞ P.symm P.target)
    (Q : V → ℝ) (hQ : ContDiff ℝ ∞ Q) (H : ℝ → ℝ) (a k : ℝ) (hk : k ≠ 0)
    (hProfile : ∀ s ∈ P.source, H s = a + k * (P s) ^ 2)
    (hHeight : ∀ z : ℝ × V, L z ∈ c.target → f (c.symm (L z)) = a + k * z.1 ^ 2 + Q z.2) :
    ∃ (T C : OpenPartialHomeomorph (ℝ × V) M),
      T.source = {z | z.1 ∈ P.source ∧ L (P z.1, z.2) ∈ c.target} ∧
      ContMDiffOn (J (V := V)) (Model D) ∞ T T.source ∧
      ContMDiffOn (Model D) (J (V := V)) ∞ T.symm T.target ∧
      ContMDiffOn (J (V := V)) (Model D) ∞ C C.source ∧
      ContMDiffOn (Model D) (J (V := V)) ∞ C.symm C.target ∧
      (∀ z, T z = c.symm (L (P z.1, z.2))) ∧
      (∀ z ∈ T.source, f (T z) = H z.1 + Q z.2) ∧ (∀ z ∈ C.source, f (C z) = z.1) ∧
      (∀ z ∈ T.source, 0 < P z.1 →
        (H z.1 + Q z.2, z.2) ∈ C.source ∧ C (H z.1 + Q z.2, z.2) = T z) ∧
      ∀ z ∈ C.source, ∃ t > 0, L (t, z.2) ∈ c.target ∧
        z.1 = a + k * t ^ 2 + Q z.2 ∧ C z = c.symm (L (t, z.2)) := by
  obtain ⟨T, hTS, hT, hTi, hTEq, hTHeight⟩ :=
    exists_morse_endpoint_parameter_coordinates f c hc hci L P hP hPi Q H a k hProfile hHeight
  obtain ⟨C, hC, hCi, hCHeight, hCEq, hCInverse⟩ :=
    exists_morse_axis_regular_height_coordinates f c hc hci L Q hQ a k hk hHeight
  refine ⟨T, C, hTS, hT, hTi, hC, hCi, hTEq, hTHeight, hCHeight, ?_, hCInverse⟩
  intro z hz hPositive
  have hz' : z ∈ {w | w.1 ∈ P.source ∧ L (P w.1, w.2) ∈ c.target} := hTS ▸ hz
  rw [hProfile z.1 hz'.1, hTEq]
  exact hCEq (P z.1) hPositive z.2 hz'.2

end

end Uniruledness.AbelianCover
