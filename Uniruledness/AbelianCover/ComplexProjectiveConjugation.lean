import Uniruledness.AbelianCover.BranchComplexProjectiveCoordinates

/-!
# Complex conjugation in projective coordinates
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

variable {I : Type}

/-- Coordinatewise conjugation on a vector of complex numbers. -/
def complexCoordinateConjugation (z : I → ℂ) : I → ℂ := fun i => starRingEnd ℂ (z i)

@[simp] theorem complexCoordinateConjugation_apply (z : I → ℂ) (i : I) :
    complexCoordinateConjugation z i = starRingEnd ℂ (z i) := rfl

@[simp] theorem complexCoordinateConjugation_involutive (z : I → ℂ) :
    complexCoordinateConjugation (complexCoordinateConjugation z) = z := by
  funext i
  simp

theorem complexCoordinateConjugation_continuous : Continuous (complexCoordinateConjugation (I := I)) :=
  continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i)

private def conjugationSemilinear : (I → ℂ) →ₛₗ[starRingEnd ℂ] (I → ℂ) where
  toFun := complexCoordinateConjugation
  map_add' x y := funext fun i => map_add (starRingEnd ℂ) (x i) (y i)
  map_smul' c x := funext fun i => map_mul (starRingEnd ℂ) c (x i)

private theorem conjugationSemilinear_injective : Function.Injective (conjugationSemilinear (I := I)) := by
  intro x y h
  change complexCoordinateConjugation x = complexCoordinateConjugation y at h
  simpa only [complexCoordinateConjugation_involutive] using congrArg complexCoordinateConjugation h

/-- Complex projective conjugation induced by the semilinear involution. -/
def complexProjectiveConjugation : ℙ ℂ (I → ℂ) → ℙ ℂ (I → ℂ) :=
  Projectivization.map conjugationSemilinear conjugationSemilinear_injective

theorem complexProjectiveConjugation_continuous : Continuous (complexProjectiveConjugation (I := I)) :=
  Projectivization.continuous_map _ complexCoordinateConjugation_continuous

theorem complexCoordinateConjugation_ne_zero {z : I → ℂ} (hz : z ≠ 0) :
    complexCoordinateConjugation z ≠ 0 := by
  intro h
  apply hz
  have h' := congrArg complexCoordinateConjugation h
  rw [complexCoordinateConjugation_involutive] at h'
  exact h'.trans (funext fun i => by simp)

@[simp] theorem complexProjectiveConjugation_mk (z : I → ℂ) (hz : z ≠ 0) :
    complexProjectiveConjugation (Projectivization.mk ℂ z hz) =
      Projectivization.mk ℂ (complexCoordinateConjugation z) (complexCoordinateConjugation_ne_zero hz) := by
  rw [complexProjectiveConjugation, Projectivization.map_mk]
  rfl

@[simp] theorem complexProjectiveConjugation_involutive (q : ℙ ℂ (I → ℂ)) :
    complexProjectiveConjugation (complexProjectiveConjugation q) = q := by
  induction q using Projectivization.ind with
  | h z hz =>
    simp only [complexProjectiveConjugation_mk]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      ⟨1, by rw [one_smul, complexCoordinateConjugation_involutive]⟩

variable [Fintype I] [DecidableEq I]

/-- The normalized affine coordinates transform by ordinary coordinate conjugation. -/
theorem complexProjectiveConjugation_coordinate (i : I) (z : {j : I // j ≠ i} → ℂ) :
    complexProjectiveConjugation (complexProjectiveCoordinateMap i z) =
      complexProjectiveCoordinateMap i (complexCoordinateConjugation z) := by
  unfold complexProjectiveCoordinateMap
  rw [complexProjectiveConjugation_mk]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩
  funext j
  by_cases h : j = i <;> simp [complexProjectiveChartVector, h]

/-- The same formula holds for the normalization's ordered radical coordinates. -/
theorem complexProjectiveConjugation_branchChart (π : Equiv.Perm (Fin 4)) (z : Fin 3 → ℂ) :
    complexProjectiveConjugation (branchComplexProjectiveChart π z) =
      branchComplexProjectiveChart π (complexCoordinateConjugation z) := by
  rw [branchComplexProjectiveChart_eq_mk_radicalVector, complexProjectiveConjugation_mk,
    branchComplexProjectiveChart_eq_mk_radicalVector]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, ?_⟩
  rw [one_smul]
  funext j
  rw [← π.apply_symm_apply j]
  refine Fin.lastCases ?_ (fun k => ?_) (π.symm j) <;> simp

end

end Uniruledness.AbelianCover
