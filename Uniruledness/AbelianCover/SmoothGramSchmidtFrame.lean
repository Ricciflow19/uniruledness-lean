import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul

/-! Gram-Schmidt orthonormalization preserves smoothness for a
parameterized pointwise independent frame. -/

namespace Uniruledness.AbelianCover

open Finset InnerProductSpace Set Submodule
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

variable {P H M E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ P H}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unnormalized columns of Gram-Schmidt are smooth wherever
the original columns are pointwise independent. -/
theorem contMDiff_gramSchmidt_frame {n : ℕ∞ω} {d : ℕ} {v : M → Fin d → E}
    (hv : ∀ j, ContMDiff I 𝓘(ℝ, E) n (fun x => v x j))
    (hLI : ∀ x, LinearIndependent ℝ (v x)) (j : Fin d) :
    ContMDiff I 𝓘(ℝ, E) n (fun x => gramSchmidt ℝ (v x) j) := by
  refine (show WellFounded ((· < ·) : Fin d → Fin d → Prop) from wellFounded_lt).induction
    (C := fun i => ContMDiff I 𝓘(ℝ, E) n (fun x => gramSchmidt ℝ (v x) i)) j ?_
  intro j ih
  have hEq : (fun x => gramSchmidt ℝ (v x) j) =
      fun x => v x j - ∑ i ∈ Iio j, (ℝ ∙ gramSchmidt ℝ (v x) i).starProjection (v x j) :=
    funext fun x => gramSchmidt_def ℝ (v x) j
  rw [hEq]
  apply (hv j).sub
  apply contMDiff_finsetSum
  intro i hi
  have hS := ih i (Finset.mem_Iio.mp hi)
  have hN : ContMDiff I 𝓘(ℝ, ℝ) n (fun x => ‖gramSchmidt ℝ (v x) i‖ ^ 2) :=
    (contDiff_norm_sq (𝕜 := ℝ) (n := n)).contMDiff.comp hS
  have hInner : ContMDiff I 𝓘(ℝ, ℝ) n (fun x => ⟪gramSchmidt ℝ (v x) i, v x j⟫_ℝ) :=
    (((innerSL ℝ (E := E)).contDiff (n := n)).contMDiff.comp hS).clm_apply (hv j)
  have hNZ (x : M) : ‖gramSchmidt ℝ (v x) i‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i (hLI x)))
  have h := (hInner.smul (hN.inv₀ hNZ)).smul hS
  exact h.congr fun x => by
    rw [starProjection_singleton, div_eq_mul_inv]
    rfl

/-- Normalizing the Gram-Schmidt columns preserves smoothness. -/
theorem contMDiff_gramSchmidtNormed_frame {n : ℕ∞ω} {d : ℕ} {v : M → Fin d → E}
    (hv : ∀ j, ContMDiff I 𝓘(ℝ, E) n (fun x => v x j))
    (hLI : ∀ x, LinearIndependent ℝ (v x)) (j : Fin d) :
    ContMDiff I 𝓘(ℝ, E) n (fun x => gramSchmidtNormed ℝ (v x) j) := by
  have hS := contMDiff_gramSchmidt_frame hv hLI j
  have hNZ (x : M) : gramSchmidt ℝ (v x) j ≠ 0 := gramSchmidt_ne_zero j (hLI x)
  have hN : ContMDiff I 𝓘(ℝ, ℝ) n (fun x => ‖gramSchmidt ℝ (v x) j‖) :=
    fun x => (contDiffAt_norm ℝ (hNZ x)).contMDiffAt.comp x (hS x)
  exact (hN.inv₀ (fun x => norm_ne_zero_iff.mpr (hNZ x))).smul hS

end

end Uniruledness.AbelianCover
