import Uniruledness.AbelianCover.SmoothCircleRealParameter
import Uniruledness.AbelianCover.RotationalClutchingFrame

/-! Move an embedded circle with a smooth periodic lift
to the standard smooth complex circle. -/

namespace Uniruledness.AbelianCover

open Function Module Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

local instance immersiveCircleFromPeriodicLiftDim : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

variable {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]

private abbrev R := 𝓘(ℝ, ℝ)

/-- An embedded additive circle with a smooth immersive
periodic real lift gives an immersed embedding of the
complex unit circle, preserving its closed image. -/
theorem immersive_circle_of_periodic_lift
    (loop : C(AddCircle (1 : ℝ), Y)) (hLoop : IsClosedEmbedding loop)
    (lift : ℝ → Y) (hLift : ContMDiff R 𝓘(ℝ, F) ∞ lift)
    (hPer : Periodic lift 1) (hImm : ∀ t, Injective (mfderiv R 𝓘(ℝ, F) lift t))
    (hAgree : ∀ t : I, loop (unitIntervalCircle t) = lift t.val) :
    let E := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
    let g := loop.comp (⟨E.symm, E.symm.continuous⟩ : C(Circle, AddCircle (1 : ℝ)))
    IsClosedEmbedding g ∧ ContMDiff (𝓡 1) 𝓘(ℝ, F) ∞ g ∧
      (∀ z : Circle, Injective (mfderiv (𝓡 1) 𝓘(ℝ, F) g z)) ∧
      ∀ t, g (Circle.exp (2 * Real.pi * t)) = lift t := by
  intro E g
  have hEq (t : ℝ) : g (Circle.exp (2 * Real.pi * t)) = lift t := by
    have hE : E (t : AddCircle (1 : ℝ)) = Circle.exp (2 * Real.pi * t) := by
      dsimp [E]
      rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
    let s : I := ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have hInteger : ((↑(⌊t⌋) : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨⌊t⌋, by simp [zsmul_eq_mul]⟩
    have hClass : unitIntervalCircle s = (t : AddCircle (1 : ℝ)) := by
      change ((Int.fract t : ℝ) : AddCircle (1 : ℝ)) = _
      conv_rhs => rw [← Int.fract_add_floor t, AddCircle.coe_add, hInteger, add_zero]
    have hL := hPer.int_mul ⌊t⌋ (Int.fract t)
    rw [mul_one, Int.fract_add_floor] at hL
    rw [← hE]
    change loop (E.symm (E (t : AddCircle (1 : ℝ)))) = lift t
    rw [E.symm_apply_apply, ← hClass, hAgree]
    exact hL.symm
  exact ⟨hLoop.comp E.symm.isClosedEmbedding, contMDiff_circle_of_smooth_real_lift g lift hLift hEq,
    injective_mfderiv_circle_of_immersive_real_lift g lift hLift hImm hEq, hEq⟩

end

end Uniruledness.AbelianCover
