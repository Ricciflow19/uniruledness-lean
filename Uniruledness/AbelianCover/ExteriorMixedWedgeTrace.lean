import Uniruledness.AbelianCover.ExteriorOffDiagonalWedge

/-!
# The top wedge depends only on the plane-wise diagonal part
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {I M : Type*} [DecidableEq I] [AddCommGroup M] [Module ℝ M]

/-- The mixed top wedge with a form given in plane coordinates. The
off-diagonal pairs may occur with arbitrary coefficients. -/
theorem exteriorMixedWedge_relativeTrace {K : Type*}
    (s : Finset I) (t : Finset K) (e : I → Fin 2 → M) (w r : I → ℝ)
    (i j : K → I) (a b : K → Fin 2) (c : K → ℝ)
    (hs : s.Nonempty) (hW : ∀ u ∈ s, w u ≠ 0)
    (hI : ∀ k ∈ t, i k ∈ s) (hJ : ∀ k ∈ t, j k ∈ s)
    (hDifferent : ∀ k ∈ t, i k ≠ j k) :
    let pair (u : I) := exteriorCovectorPair (e u 0) (e u 1)
    let ω := ∑ u ∈ s, algebraMap ℝ (ExteriorAlgebra ℝ M) (w u) * pair u
    let ρ := (∑ u ∈ s, algebraMap ℝ (ExteriorAlgebra ℝ M) (r u) * pair u) +
      ∑ k ∈ t, algebraMap ℝ (ExteriorAlgebra ℝ M) (c k) *
        exteriorCovectorPair (e (i k) (a k)) (e (j k) (b k))
    s.card • (ρ * ω ^ (s.card - 1)) =
      algebraMap ℝ (ExteriorAlgebra ℝ M) (∑ u ∈ s, r u / w u) * ω ^ s.card := by
  dsimp only
  rw [add_mul, Finset.sum_mul]
  have hZero (k : K) (hk : k ∈ t) :
      exteriorCovectorPair (e (i k) (a k)) (e (j k) (b k)) *
        (∑ u ∈ s, algebraMap ℝ (ExteriorAlgebra ℝ M) (w u) *
          exteriorCovectorPair (e u 0) (e u 1)) ^ (s.card - 1) = 0 :=
    exteriorOffDiagonal_wedge_top_eq_zero s e w (hI k hk) (hJ k hk)
      (hDifferent k hk) (a k) (b k)
  rw [Finset.sum_eq_zero (fun k hk => by rw [mul_assoc, hZero k hk, mul_zero]), add_zero]
  exact exteriorDiagonalWedge_relativeTrace s (fun u => e u 0) (fun u => e u 1) w r hs hW

end

end Uniruledness.AbelianCover
