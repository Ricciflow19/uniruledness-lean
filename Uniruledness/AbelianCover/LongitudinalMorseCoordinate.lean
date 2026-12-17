import Uniruledness.AbelianCover.QuadraticMorseAxisSplitting

/-! Matching two quadratic charts that use the same oriented
longitudinal line does not alter that longitudinal coordinate. -/

namespace Uniruledness.AbelianCover

open scoped InnerProductSpace

noncomputable section

variable {E V E' V' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V']

/-- A quadratic coordinate change fixing the longitudinal axis
preserves the longitudinal coordinate. -/
theorem longitudinal_coordinate_eq_of_quadratic_morse_axis
    (L : (ℝ × (E × V)) ≃L[ℝ] (ℝ × (E' × V')))
    (hAxis : ∀ t, L (t, 0) = (t, 0))
    (hQ : ∀ t z, -(L (t, z)).1 ^ 2 + quadraticMorseFunction (L (t, z)).2 =
      -t ^ 2 + quadraticMorseFunction z) :
    ∀ t z, (L (t, z)).1 = t ∧ (L (t, z)).2 = (L (0, z)).2 := by
  intro t z
  have hAdd (u : ℝ) : L (u, z) = (u, 0) + L (0, z) := by
    rw [show (u, z) = ((u, 0) : ℝ × (E × V)) + (0, z) by simp, map_add, hAxis]
  have hQ₀ := hQ 0 z
  have hQ₁ := hQ 1 z
  rw [hAdd 1] at hQ₁
  change -(1 + (L (0, z)).1) ^ 2 + quadraticMorseFunction (0 + (L (0, z)).2) =
    -(1 : ℝ) ^ 2 + quadraticMorseFunction z at hQ₁
  rw [zero_add] at hQ₁
  have hFst : (L (0, z)).1 = 0 := by nlinarith
  rw [hAdd t]
  exact ⟨by change t + (L (0, z)).1 = t; rw [hFst, add_zero],
    by change 0 + (L (0, z)).2 = (L (0, z)).2; rw [zero_add]⟩

/-- A common incoming axis in an upper Morse chart determines
the same first coordinate after splitting off its perpendicular space. -/
theorem negative_morse_axis_coordinate_change
    [FiniteDimensional ℝ E'] [FiniteDimensional ℝ V']
    (w : E') (hw : ‖w‖ = 1)
    (L : (ℝ × (E × V)) ≃L[ℝ] (E' × V'))
    (hAxis : ∀ t, L (t, 0) = (t • w, 0))
    (hQ : ∀ t z, quadraticMorseFunction (L (t, z)) = -t ^ 2 + quadraticMorseFunction z) :
    let A := L.trans (negativeMorseAxisLinearEquiv w hw).symm
    (∀ t z, (A (t, z)).1 = t ∧ (A (t, z)).2 = (A (0, z)).2) ∧
    (∀ t z, quadraticMorseFunction (A (t, z)).2 = quadraticMorseFunction z) ∧
    ∀ t, A (t, 0) = (t, 0) := by
  let S := negativeMorseAxisLinearEquiv (V := V') w hw
  let A := L.trans S.symm
  have hAS (t : ℝ) (z : E × V) : S (A (t, z)) = L (t, z) := S.apply_symm_apply _
  have hAA (t : ℝ) : A (t, 0) = (t, 0) := by
    apply S.injective
    rw [hAS, hAxis, negativeMorseAxisLinearEquiv_zero_transverse]
  have hAQ (t : ℝ) (z : E × V) :
      -(A (t, z)).1 ^ 2 + quadraticMorseFunction (A (t, z)).2 = -t ^ 2 + quadraticMorseFunction z := by
    rw [← quadraticMorseFunction_negative_axis w hw, Prod.mk.eta, hAS, hQ]
  have h₁ := longitudinal_coordinate_eq_of_quadratic_morse_axis A hAA hAQ
  exact ⟨h₁, fun t z => add_left_cancel (by simpa only [(h₁ t z).1] using hAQ t z), hAA⟩

end

end Uniruledness.AbelianCover
