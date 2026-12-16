import Uniruledness.AbelianCover.QuadraticMorseAxisSplitting

/-! At adjacent Morse indices the transverse forms along
a chosen outgoing and incoming axis can use the same vector
space and the same quadratic height. -/

namespace Uniruledness.AbelianCover

open Module
open scoped InnerProductSpace

noncomputable section

variable {E V E' V' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']

/-- Orthogonal splitting removes one positive direction at
the lower critical point and one negative direction at the
upper one. For adjacent indices, the remaining quadratic
forms are isometric. -/
theorem exists_adjacent_quadraticMorse_axis_coordinates
    (v : V) (hv : ‖v‖ = 1) (e : E') (he : ‖e‖ = 1)
    (hIndex : finrank ℝ E' = finrank ℝ E + 1)
    (hCoindex : finrank ℝ V = finrank ℝ V' + 1) :
    ∃ (L : (ℝ × (E × OrthogonalTo v)) ≃L[ℝ] (E × V))
      (U : (ℝ × (E × OrthogonalTo v)) ≃L[ℝ] (E' × V')),
      (∀ t : ℝ, L (t, 0) = (0, t • v) ∧ U (t, 0) = (t • e, 0)) ∧
      ∀ t w, quadraticMorseFunction (L (t, w)) = t ^ 2 + quadraticMorseFunction w ∧
        quadraticMorseFunction (U (t, w)) = -(t ^ 2) + quadraticMorseFunction w := by
  have hv₀ : v ≠ 0 := fun h => by simp [h] at hv
  have he₀ : e ≠ 0 := fun h => by simp [h] at he
  let : Fact (finrank ℝ E' = finrank ℝ E + 1) := ⟨hIndex⟩
  let : Fact (finrank ℝ V = finrank ℝ V' + 1) := ⟨hCoindex⟩
  let A : E ≃ₗᵢ[ℝ] OrthogonalTo e :=
    (stdOrthonormalBasis ℝ E).equiv (OrthonormalBasis.fromOrthogonalSpanSingleton (finrank ℝ E) he₀) (Equiv.refl _)
  let B : OrthogonalTo v ≃ₗᵢ[ℝ] V' :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton (finrank ℝ V') hv₀).equiv (stdOrthonormalBasis ℝ V') (Equiv.refl _)
  let D := ((LinearEquiv.refl ℝ ℝ).prodCongr
    (A.toLinearEquiv.prodCongr B.toLinearEquiv)).toContinuousLinearEquiv
  let L := positiveMorseAxisLinearEquiv (E := E) v hv
  let U := D.trans (negativeMorseAxisLinearEquiv (V := V') e he)
  refine ⟨L, U, ?_, ?_⟩
  · intro t
    refine ⟨positiveMorseAxisLinearEquiv_zero_transverse v hv t, ?_⟩
    have hD : D (t, 0) = (t, (0 : OrthogonalTo e × V')) := by
      change (t, (A 0, B 0)) = (t, (0, 0))
      rw [map_zero, map_zero]
    change negativeMorseAxisLinearEquiv e he (D (t, 0)) = (t • e, 0)
    rw [hD, negativeMorseAxisLinearEquiv_zero_transverse]
  · intro t w
    refine ⟨quadraticMorseFunction_positive_axis v hv t w, ?_⟩
    change quadraticMorseFunction (negativeMorseAxisLinearEquiv e he (t, (A w.1, B w.2))) = _
    rw [quadraticMorseFunction_negative_axis]
    simp only [quadraticMorseFunction, A.norm_map, B.norm_map]

end

end Uniruledness.AbelianCover
