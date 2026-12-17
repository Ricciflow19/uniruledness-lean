import Uniruledness.AbelianCover.BranchFiberJacobian

/-!
# Rank of branch equations in the projective fibre
-/

namespace Uniruledness.AbelianCover

variable {K : Type*} [Field K]

theorem branchFiberPair_first (f₀ g₀ f₁ g₁ x y : K)
    (h₀ : 1 + x * f₀ + y * g₀ = 0) (h₁ : 1 + x * f₁ + y * g₁ = 0)
    (hne : (f₀, g₀) ≠ (f₁, g₁)) : f₀ * g₁ - f₁ * g₀ ≠ 0 := by
  intro h
  apply hne
  apply Prod.ext
  · linear_combination f₀ * h₁ - f₁ * h₀ - y * h
  · linear_combination g₀ * h₁ - g₁ * h₀ + x * h

theorem branchFiberPair_second (f₀ g₀ f₁ g₁ u y : K)
    (h₀ : u + f₀ + y * g₀ = 0) (h₁ : u + f₁ + y * g₁ = 0)
    (hne : (f₀, g₀) ≠ (f₁, g₁)) : g₀ ≠ g₁ := by
  intro h
  apply hne
  refine Prod.ext ?_ h
  linear_combination h₀ - h₁ - y * h

theorem branchFiberPair_third (f₀ g₀ f₁ g₁ u x : K)
    (h₀ : u + x * f₀ + g₀ = 0) (h₁ : u + x * f₁ + g₁ = 0)
    (hne : (f₀, g₀) ≠ (f₁, g₁)) : f₀ ≠ f₁ := by
  intro h
  apply hne
  refine Prod.ext h ?_
  linear_combination h₀ - h₁ - x * h

/-- Three fibre equations can vanish at a nonzero homogeneous coordinate
vector only if the determinant of their coefficient rows vanishes. -/
theorem branchFiberDet_eq_zero_of_commonZero (a b c : Fin 3 → K) (u x y : K)
    (hv : u ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0) (h : ∀ i, a i * u + b i * x + c i * y = 0) :
    branchFiberDet a b c = 0 := by
  have hu : branchFiberDet a b c * u = 0 := by
    unfold branchFiberDet
    linear_combination (b 1 * c 2 - b 2 * c 1) * h 0 -
      (b 0 * c 2 - b 2 * c 0) * h 1 + (b 0 * c 1 - b 1 * c 0) * h 2
  have hx : branchFiberDet a b c * x = 0 := by
    unfold branchFiberDet
    linear_combination (c 1 * a 2 - c 2 * a 1) * h 0 -
      (c 0 * a 2 - c 2 * a 0) * h 1 + (c 0 * a 1 - c 1 * a 0) * h 2
  have hy : branchFiberDet a b c * y = 0 := by
    unfold branchFiberDet
    linear_combination (a 1 * b 2 - a 2 * b 1) * h 0 -
      (a 0 * b 2 - a 2 * b 0) * h 1 + (a 0 * b 1 - a 1 * b 0) * h 2
  rcases hv with h | h | h
  · exact (mul_eq_zero.mp hu).resolve_right h
  · exact (mul_eq_zero.mp hx).resolve_right h
  · exact (mul_eq_zero.mp hy).resolve_right h

end Uniruledness.AbelianCover
