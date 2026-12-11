import Uniruledness.AppendixA.ComplexProjectiveCoordinateTopology

/-!
# Diagonal changes of homogeneous complex coordinates
-/

namespace Uniruledness.AppendixA

open Set Topology
open scoped LinearAlgebra.Projectivization

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private def complexDiagonalLinear (u : I → ℂˣ) : (I → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun x i := (u i : ℂ) * x i
  map_add' x y := funext fun i => mul_add _ _ _
  map_smul' c x := funext fun i => mul_left_comm _ _ _

private theorem complexDiagonalLinear_injective (u : I → ℂˣ) :
    Function.Injective (complexDiagonalLinear u) := by
  intro x y h
  funext i
  exact mul_left_cancel₀ (u i).ne_zero (congrFun h i)

/-- Scale the homogeneous coordinates by nonzero complex numbers. -/
def complexProjectiveDiagonal (u : I → ℂˣ) : ℙ ℂ (I → ℂ) → ℙ ℂ (I → ℂ) :=
  Projectivization.map (complexDiagonalLinear u) (complexDiagonalLinear_injective u)

theorem complexProjectiveDiagonal_continuous (u : I → ℂˣ) :
    Continuous (complexProjectiveDiagonal u) :=
  Projectivization.continuous_map _ (continuous_pi fun i => continuous_const.mul (continuous_apply i))

theorem complexProjectiveDiagonal_one : complexProjectiveDiagonal (1 : I → ℂˣ) = id := by
  funext q
  induction q using Projectivization.ind with
  | h x hx =>
    rw [complexProjectiveDiagonal, Projectivization.map_mk]
    change Projectivization.mk ℂ (complexDiagonalLinear (1 : I → ℂˣ) x) _ = Projectivization.mk ℂ x hx
    refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩
    ext i
    simp [complexDiagonalLinear]

theorem complexProjectiveDiagonal_mul (u w : I → ℂˣ) :
    complexProjectiveDiagonal (u * w) = complexProjectiveDiagonal u ∘ complexProjectiveDiagonal w := by
  funext q
  induction q using Projectivization.ind with
  | h x hx =>
    simp only [Function.comp_apply, complexProjectiveDiagonal, Projectivization.map_mk]
    refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩
    ext i
    simp [complexDiagonalLinear, mul_assoc]

set_option maxHeartbeats 8000000 in
/-- On a normalized affine chart the multiplier of coordinate `j`
is the ratio between the multipliers of `j` and the denominator. -/
theorem complexProjectiveDiagonal_coordinate (u : I → ℂˣ) (i : I)
    (z : {j : I // j ≠ i} → ℂ) :
    complexProjectiveDiagonal u (complexProjectiveCoordinateMap i z) =
      complexProjectiveCoordinateMap i (fun j => ((u j.val : ℂ) / (u i : ℂ)) * z j) := by
  unfold complexProjectiveDiagonal complexProjectiveCoordinateMap
  rw [Projectivization.map_mk]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨u i, ?_⟩
  ext j
  change (u i : ℂ) * complexProjectiveChartVector i (fun k => ((u k.val : ℂ) / (u i : ℂ)) * z k) j =
    (u j : ℂ) * complexProjectiveChartVector i z j
  by_cases hj : j = i
  · subst j
    simp [complexProjectiveChartVector]
  · simp only [complexProjectiveChartVector, dif_neg hj]
    field_simp [(u i).ne_zero] <;> ring

end

end Uniruledness.AppendixA
