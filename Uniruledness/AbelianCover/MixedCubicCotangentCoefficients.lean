import Uniruledness.AbelianCover.NormalizationMixedCubicPolydisc
import Uniruledness.AbelianCover.CubicCotangentCharacterDescent

/-!
# Joint descent of the chart coefficients of a cotangent character
-/

namespace Uniruledness.AbelianCover

open Complex Set

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Cotangent := V →L[ℂ] ℂ

/-- The branch weight of a covector coefficient is reduced by one in
its normal direction. The weights of tangent coefficients stay the same. -/
def cubicCotangentCoefficientWeight (a : Fin 3 → Fin 3) (i j : Fin 3) : Fin 3 :=
  if i = j then cubicNormalWeight (a j) else a j

private theorem cubicSingleCoordinateRotation_basis (j i : Fin 3) (u : ℂ) :
    cubicSingleCoordinateRotation j u (Pi.single i 1) =
      (if i = j then u else 1) • (Pi.single i 1 : V) := by
  rw [cubicSingleCoordinateRotation_apply_update]
  funext k
  by_cases hji : i = j
  · subst i
    by_cases hk : k = j <;> simp [hk, Pi.smul_apply, smul_eq_mul]
  · by_cases hk : k = j <;> simp [hk, hji, Ne.symm hji, Pi.single_apply, Pi.smul_apply]

set_option maxHeartbeats 8800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The scalar coefficients of an analytic cotangent deck character
descend simultaneously across a polydisc of cubic branch coordinates. -/
theorem mixedCubicCotangentPolydisc_weightedDescent {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (B : Finset (Fin 3)) (a : Fin 3 → Fin 3) (c : V) (s r : Fin 3 → ℝ)
    (hC : ∀ j ∈ B, c j = 0) (hs : ∀ j ∈ B, 0 < s j ∧ s j < r j)
    (ω : V → Cotangent) (hω : DifferentiableOn ℂ ω (complexCoordinatePolydisc c r))
    (hWeight : ∀ j ∈ B, ∀ k : Fin 3, ∀ x ∈ complexCoordinatePolydisc c r,
      (ω (Function.update x j (ξ ^ (k : ℕ) * x j))).comp (cubicSingleCoordinateRotation j (ξ ^ (k : ℕ))) =
        ξ ^ ((k : ℕ) * (a j : ℕ)) • ω x) :
    ∃ g : Fin 3 → V → ℂ,
      (∀ i, DifferentiableOn ℂ (g i)
        (complexCoordinatePolydisc c (mixedCubicPolydiscRadii B (fun j => s j ^ 3) r))) ∧
      ∀ x ∈ complexCoordinatePolydisc c (mixedCubicPolydiscRadii B s r), ∀ i,
        ω x (Pi.single i 1) =
          (∏ j ∈ B, x j ^ (cubicCotangentCoefficientWeight a i j : ℕ)) *
            g i (mixedCubicBaseCoordinates B x) := by
  let F (i : Fin 3) (x : V) := ω x (Pi.single i 1)
  have hF (i : Fin 3) : DifferentiableOn ℂ (F i) (complexCoordinatePolydisc c r) :=
    hω.clm_apply (differentiableOn_const _)
  have hW (i j : Fin 3) (hj : j ∈ B) (k : Fin 3) (x : V) (hx : x ∈ complexCoordinatePolydisc c r) :
      F i (Function.update x j (ξ ^ (k : ℕ) * x j)) =
        ξ ^ ((k : ℕ) * (cubicCotangentCoefficientWeight a i j : ℕ)) * F i x := by
    have h := congrArg (fun L : Cotangent => L (Pi.single i 1)) (hWeight j hj k x hx)
    simp only [ContinuousLinearMap.comp_apply, cubicSingleCoordinateRotation_basis, map_smul,
      smul_apply, smul_eq_mul] at h
    by_cases hi : i = j
    · subst i
      simp only [cubicCotangentCoefficientWeight, ite_true] at h ⊢
      apply mul_left_cancel₀ (pow_ne_zero _ (hξ.ne_zero (by decide)))
      change ξ ^ (k : ℕ) * ω (Function.update x j (ξ ^ (k : ℕ) * x j)) (Pi.single j 1) = _
      rw [h, ← mul_assoc, cubicNormalWeight_character hξ (a j) k]
    · simpa only [hi, ite_false, one_mul, F, cubicCotangentCoefficientWeight] using h
  choose g hg hEq using fun i =>
    mixedCubicPolydisc_weightedDescent hξ B (cubicCotangentCoefficientWeight a i)
      c s r hC hs (F i) (hF i) (fun j hj k x hx => hW i j hj k x hx)
  exact ⟨g, hg, fun x hx i => (hEq i x hx).symm⟩

end

end Uniruledness.AbelianCover
