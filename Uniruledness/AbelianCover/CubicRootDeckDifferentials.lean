import Mathlib.Tactic.Ring
import Uniruledness.AbelianCover.CotangentAlgebraMaps
import Uniruledness.AbelianCover.MixedChartRamification

/-!
# Root scaling on the relative differentials of mixed charts
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential

noncomputable section

variable {A ι : Type*} [CommRing A]

/-- Multiplying the chosen roots by cube roots of unity preserves the
defining equations of the cubic algebra. -/
def cubicRootScale (a : ι → A) (t : ι → A) (ht : ∀ i, t i ^ 3 = 1) :
    CubicRootAlgebra a →ₐ[A] CubicRootAlgebra a :=
  cubicRootLift a (fun i => algebraMap A (CubicRootAlgebra a) (t i) * cubicRoot a i) (fun i => by
    rw [mul_pow, ← map_pow, ht i, map_one, one_mul, cubicRoot_cube])

@[simp]
theorem cubicRootScale_root (a t : ι → A) (ht : ∀ i, t i ^ 3 = 1) (i : ι) :
    cubicRootScale a t ht (cubicRoot a i) = algebraMap A (CubicRootAlgebra a) (t i) * cubicRoot a i :=
  cubicRootLift_root _ _ _ _

theorem cubicRootScale_comp (a t u : ι → A) (ht : ∀ i, t i ^ 3 = 1) (hu : ∀ i, u i ^ 3 = 1) :
    (cubicRootScale a t ht).comp (cubicRootScale a u hu) =
      cubicRootScale a (fun i => t i * u i) (fun i => by rw [mul_pow, ht i, hu i, one_mul]) := by
  apply cubicRootHom_ext
  intro i
  simp only [AlgHom.comp_apply, cubicRootScale_root, map_mul, AlgHom.commutes]
  ring

/-- Root scaling is invertible, with inverse obtained by squaring the
three root-of-unity factors. -/
def cubicRootScaleEquiv (a t : ι → A) (ht : ∀ i, t i ^ 3 = 1) : CubicRootAlgebra a ≃ₐ[A] CubicRootAlgebra a := by
  let u (i : ι) := t i ^ 2
  have hu (i : ι) : u i ^ 3 = 1 := by
    change (t i ^ 2) ^ 3 = 1
    rw [← pow_mul, show (2 : ℕ) * 3 = 3 * 2 by decide, pow_mul, ht i, one_pow]
  have htu (i : ι) : t i * u i = 1 := by
    change t i * t i ^ 2 = 1
    rw [← pow_succ', ht i]
  apply AlgEquiv.ofAlgHom (cubicRootScale a t ht) (cubicRootScale a u hu)
  · rw [cubicRootScale_comp]
    apply cubicRootHom_ext
    intro i
    simp [htu i]
  · rw [cubicRootScale_comp]
    apply cubicRootHom_ext
    intro i
    simp [mul_comm (u i) (t i), htu i]

variable {K : Type*} [CommRing K] [Algebra K A]

/-- The cubic scaling when its character values come from the ground ring. -/
def mixedChartRootScale (a : Fin 3 → A) (t : Fin 3 → K) (ht : ∀ i, t i ^ 3 = 1) :
    CubicRootAlgebra a →ₐ[K] CubicRootAlgebra a :=
  (cubicRootScale a (algebraMap K A ∘ t) (fun i => by
    change (algebraMap K A (t i)) ^ 3 = 1
    rw [← map_pow, ht i, map_one])).restrictScalars K

theorem mixedChartRootScale_coordinate (a r : Fin 3 → A) (J : Finset (Fin 3)) (t : Fin 3 → K)
    (ht : ∀ i, t i ^ 3 = 1) (i : Fin 3) :
    mixedChartRootScale a t ht (mixedChartAffineCoordinates A a r J i) =
      if i ∈ J then t i • mixedChartAffineCoordinates A a r J i else mixedChartAffineCoordinates A a r J i := by
  unfold mixedChartAffineCoordinates
  by_cases hi : i ∈ J
  · simp only [hi, if_true, mixedChartRootScale, AlgHom.restrictScalars_apply, cubicRootScale_root,
      Function.comp_apply, ← IsScalarTower.algebraMap_apply]
    exact (Algebra.smul_def (t i) (cubicRoot a i)).symm
  · simp only [hi, if_false, mixedChartRootScale, AlgHom.restrictScalars_apply, AlgHom.commutes]

/-- The actual mixed coordinate differential has the same character as
the active root, and the ground coordinates in inactive directions are fixed. -/
theorem mixedChartRootScale_differential (a r : Fin 3 → A) (J : Finset (Fin 3)) (t : Fin 3 → K)
    (ht : ∀ i, t i ^ 3 = 1) (i : Fin 3) :
    let P := CubicRootAlgebra a
    let x := mixedChartAffineCoordinates A a r J i
    cotangentOfAlgHom (mixedChartRootScale a t ht) (D K P x) =
      if i ∈ J then t i • D K P x else D K P x := by
  dsimp only
  rw [cotangentOfAlgHom_D, mixedChartRootScale_coordinate]
  by_cases hi : i ∈ J <;> simp [hi, map_smul]

end

end Uniruledness.AbelianCover
