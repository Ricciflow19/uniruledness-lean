import Uniruledness.AbelianCover.ParametricCubicCauchyDescent

/-!
# The cotangent character expansion near a cubic branch
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The diagonal action on the tangent space of a cubic coordinate. -/
def cubicCoordinateMultiplier (m : ℂ) : H × ℂ →L[ℂ] H × ℂ :=
  (ContinuousLinearMap.id ℂ H).prodMap (m • ContinuousLinearMap.id ℂ ℂ)

/-- Pulling back a normal covector under the rotation shifts
its coefficient's character by one. -/
def cubicNormalWeight (a : Fin 3) : Fin 3 :=
  ⟨((a : ℕ) + 2) % 3, Nat.mod_lt _ (by decide)⟩

/-- The normal coordinate rotation restores the original character
after the coefficient weight has been lowered. -/
theorem cubicNormalWeight_character {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (a j : Fin 3) :
    ξ ^ (j : ℕ) * ξ ^ ((j : ℕ) * (cubicNormalWeight a : ℕ)) =
      ξ ^ ((j : ℕ) * (a : ℕ)) := by
  have hPow : ξ ^ ((j : ℕ) * 3) = 1 := by
    rw [Nat.mul_comm (j : ℕ) 3, pow_mul, hξ.pow_eq_one, one_pow]
  fin_cases a
  · change ξ ^ (j : ℕ) * ξ ^ ((j : ℕ) * 2) = ξ ^ ((j : ℕ) * 0)
    rw [← pow_add, show (j : ℕ) + (j : ℕ) * 2 = (j : ℕ) * 3 by omega, hPow, Nat.mul_zero, pow_zero]
  · change ξ ^ (j : ℕ) * ξ ^ ((j : ℕ) * 0) = ξ ^ ((j : ℕ) * 1)
    simp
  · change ξ ^ (j : ℕ) * ξ ^ ((j : ℕ) * 1) = ξ ^ ((j : ℕ) * 2)
    rw [Nat.mul_one, ← pow_add, show (j : ℕ) + (j : ℕ) = (j : ℕ) * 2 by omega]

set_option maxHeartbeats 6200000 in
/-- The tangential and normal coefficients of a holomorphic covector of
cubic character type both descend holomorphically after their respective
coordinate factors are removed. The identity holds also at the branch. -/
theorem cubicCotangentCharacterDescent {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : Fin 3)
    {B : Set H} (hB : IsOpen B) {R : ℝ} (hR : 0 < R)
    {ω : H × ℂ → (H × ℂ) →L[ℂ] ℂ}
    (hω : DifferentiableOn ℂ ω (B ×ˢ closedBall 0 R))
    (hSmooth : ContDiffOn ℝ 1 ω (B ×ˢ closedBall 0 R))
    (hWeight : ∀ p ∈ B ×ˢ ball 0 R, ∀ j : Fin 3,
      (ω (p.1, ξ ^ (j : ℕ) * p.2)).comp (cubicCoordinateMultiplier (ξ ^ (j : ℕ))) =
        ξ ^ ((j : ℕ) * (a : ℕ)) • ω p) :
    ∃ (T : H × ℂ → H →L[ℂ] ℂ) (N : H × ℂ → ℂ),
      DifferentiableOn ℂ T (B ×ˢ ball 0 (R ^ 3)) ∧ DifferentiableOn ℂ N (B ×ˢ ball 0 (R ^ 3)) ∧
      ∀ p ∈ B ×ˢ ball 0 R, ∀ v : H × ℂ,
        ω p v =
          p.2 ^ (a : ℕ) * T (p.1, p.2 ^ 3) v.1 +
            p.2 ^ (cubicNormalWeight a : ℕ) * N (p.1, p.2 ^ 3) * v.2 := by
  let C := H × ℂ →L[ℂ] ℂ
  let ι := ContinuousLinearMap.inl ℂ H ℂ
  let T₀ : C →L[ℂ] H →L[ℂ] ℂ := (ContinuousLinearMap.compL ℂ H (H × ℂ) ℂ).flip ι
  let N₀ : C →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (0, 1)
  let t (p : H × ℂ) := T₀ (ω p)
  let n (p : H × ℂ) := N₀ (ω p)
  let T (p : H × ℂ) := cubicCauchyDescent a (fun z => t (p.1, z)) R p.2
  let N (p : H × ℂ) := cubicCauchyDescent (cubicNormalWeight a) (fun z => n (p.1, z)) R p.2
  have ht : DifferentiableOn ℂ t (B ×ˢ closedBall 0 R) := T₀.differentiable.comp_differentiableOn hω
  have hn : DifferentiableOn ℂ n (B ×ˢ closedBall 0 R) := N₀.differentiable.comp_differentiableOn hω
  refine ⟨T, N, cubicCauchyDescent_differentiableOn a hB hR ht
    ((T₀.restrictScalars ℝ).contDiff.comp_contDiffOn hSmooth),
    cubicCauchyDescent_differentiableOn (cubicNormalWeight a) hB hR hn
      ((N₀.restrictScalars ℝ).contDiff.comp_contDiffOn hSmooth), ?_⟩
  intro p hp v
  have hTw (j : Fin 3) : t (p.1, ξ ^ (j : ℕ) * p.2) = ξ ^ ((j : ℕ) * (a : ℕ)) • t p := by
    ext y
    have h := congrArg (fun L : C => L (y, 0)) (hWeight p hp j)
    change (ω (p.1, ξ ^ (j : ℕ) * p.2)) (y, 0) =
      ξ ^ ((j : ℕ) * (a : ℕ)) * ω p (y, 0)
    have hvec : cubicCoordinateMultiplier (ξ ^ (j : ℕ)) (y, 0) = (y, 0) := by
      simp [cubicCoordinateMultiplier]
    change (ω (p.1, ξ ^ (j : ℕ) * p.2)) (cubicCoordinateMultiplier (ξ ^ (j : ℕ)) (y, 0)) =
      ξ ^ ((j : ℕ) * (a : ℕ)) * ω p (y, 0) at h
    rw [hvec] at h
    exact h
  have hNw (j : Fin 3) :
      n (p.1, ξ ^ (j : ℕ) * p.2) = ξ ^ ((j : ℕ) * (cubicNormalWeight a : ℕ)) • n p := by
    have h := congrArg (fun L : C => L (0, 1)) (hWeight p hp j)
    have hEq : ξ ^ (j : ℕ) * n (p.1, ξ ^ (j : ℕ) * p.2) = ξ ^ ((j : ℕ) * (a : ℕ)) * n p := by
      have hvec : cubicCoordinateMultiplier (ξ ^ (j : ℕ)) (0, 1) =
          ξ ^ (j : ℕ) • ((0, 1) : H × ℂ) := by simp [cubicCoordinateMultiplier]
      change (ω (p.1, ξ ^ (j : ℕ) * p.2)) (cubicCoordinateMultiplier (ξ ^ (j : ℕ)) (0, 1)) =
        ξ ^ ((j : ℕ) * (a : ℕ)) * ω p (0, 1) at h
      rw [hvec, map_smul] at h
      exact h
    apply mul_left_cancel₀ (pow_ne_zero _ (hξ.ne_zero (by decide)))
    rw [hEq, smul_eq_mul, ← mul_assoc, cubicNormalWeight_character hξ a j]
  have hTlocal : DifferentiableOn ℂ (fun z => t (p.1, z)) (closedBall 0 R) :=
    ht.comp ((differentiable_const p.1).prodMk differentiable_id).differentiableOn
      (fun _ hz => ⟨hp.1, hz⟩)
  have hNlocal : DifferentiableOn ℂ (fun z => n (p.1, z)) (closedBall 0 R) :=
    hn.comp ((differentiable_const p.1).prodMk differentiable_id).differentiableOn
      (fun _ hz => ⟨hp.1, hz⟩)
  have htVal : p.2 ^ (a : ℕ) • T (p.1, p.2 ^ 3) = t p :=
    cubicCauchyDescent_factor hξ a hTlocal hp.2 hTw
  have hnVal : p.2 ^ (cubicNormalWeight a : ℕ) • N (p.1, p.2 ^ 3) = n p :=
    cubicCauchyDescent_factor hξ (cubicNormalWeight a) hNlocal hp.2 hNw
  have hV : v = (v.1, 0) + v.2 • (0, (1 : ℂ)) := by ext <;> simp
  calc
    ω p v = ω p ((v.1, 0) + v.2 • (0, (1 : ℂ))) := congrArg (ω p) hV
    _ = t p v.1 + n p * v.2 := by
      rw [map_add, map_smul]
      change ω p (v.1, 0) + v.2 * ω p (0, 1) = ω p (v.1, 0) + ω p (0, 1) * v.2
      rw [mul_comm v.2]
    _ = _ := by
      rw [← htVal, ← hnVal]
      rfl

end

end Uniruledness.AbelianCover
