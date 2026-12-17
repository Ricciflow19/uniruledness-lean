import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Tactic.Ring

/-! Extending the zero-radius limiting identities without changing the local blocks. -/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped Topology

noncomputable section

variable {P K : Type*} [TopologicalSpace P]

/-- Average a real matrix with its transpose. -/
def coordinateSymmetricPart (M : Matrix K K ℝ) : Matrix K K ℝ := (1 / 2 : ℝ) • (M + Mᵀ)

theorem coordinateSymmetricPart_symm (M : Matrix K K ℝ) (i j : K) :
    coordinateSymmetricPart M i j = coordinateSymmetricPart M j i := by
  simp only [coordinateSymmetricPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

theorem coordinateSymmetricPart_eq (M : Matrix K K ℝ) (hM : ∀ i j, M i j = M j i) :
    coordinateSymmetricPart M = M := by
  ext i j
  simp only [coordinateSymmetricPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, hM j i]
  ring

/-- Force the zero-radius value globally and symmetrize the full block. -/
def thinTubeLimitBlockExtension (A : ℝ → P → Matrix K K ℝ) (L : P → Matrix K K ℝ)
    (r : ℝ) (z : P) : Matrix K K ℝ :=
  coordinateSymmetricPart (if r = 0 then L z else A r z)

omit [TopologicalSpace P] in
@[simp] theorem thinTubeLimitBlockExtension_zero (A : ℝ → P → Matrix K K ℝ) (L : P → Matrix K K ℝ)
    (z : P) : thinTubeLimitBlockExtension A L 0 z = coordinateSymmetricPart (L z) := by
  simp [thinTubeLimitBlockExtension]

omit [TopologicalSpace P] in
theorem thinTubeLimitBlockExtension_symm (A : ℝ → P → Matrix K K ℝ) (L : P → Matrix K K ℝ)
    (r : ℝ) (z : P) (i j : K) :
    thinTubeLimitBlockExtension A L r z i j = thinTubeLimitBlockExtension A L r z j i :=
  coordinateSymmetricPart_symm _ i j

/-- The extension agrees with the given block near a point where the
zero-radius identities and symmetry hold locally. -/
theorem thinTubeLimitBlockExtension_eventuallyEq (A : ℝ → P → Matrix K K ℝ) (L : P → Matrix K K ℝ)
    (z₀ : P) (h₀ : ∀ᶠ z in 𝓝 z₀, A 0 z = L z)
    (hSymm : ∀ᶠ p in 𝓝 ((0 : ℝ), z₀), ∀ i j, A p.1 p.2 i j = A p.1 p.2 j i) :
    (fun p : ℝ × P => thinTubeLimitBlockExtension A L p.1 p.2) =ᶠ[𝓝 (0, z₀)] fun p => A p.1 p.2 := by
  have hT : Tendsto (Prod.snd : ℝ × P → P) (𝓝 (0, z₀)) (𝓝 z₀) := continuous_snd.continuousAt
  filter_upwards [hT.eventually h₀, hSymm] with p hp hS
  unfold thinTubeLimitBlockExtension
  by_cases hr : p.1 = 0
  · rw [ite_eq_left hr, ← hp, ← hr]
    exact coordinateSymmetricPart_eq _ hS
  · rw [ite_eq_right hr]
    exact coordinateSymmetricPart_eq _ hS

end

end Uniruledness.AbelianCover
