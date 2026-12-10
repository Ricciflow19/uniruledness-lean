import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Topology.Instances.Real.Lemmas
import Uniruledness.AppendixA.PrincipalWeilDivisors

/-!
# Extending an effective Weil divisor test to real classes
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA
open scoped TensorProduct

universe u

noncomputable section

variable (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X]

abbrev RealWeilClassGroup := ℝ ⊗[ℤ] WeilDivisorClassGroup (X := X)

def realWeilClass (d : WeilDivisorClassGroup (X := X)) : RealWeilClassGroup X :=
  1 ⊗ₜ[ℤ] d

/-- Scalar extension of an integral additive functional on Weil classes. -/
def realWeilFunctional (n : WeilDivisorClassGroup (X := X) →+ ℤ) : RealWeilClassGroup X →ₗ[ℝ] ℝ :=
  (TensorProduct.AlgebraTensorModule.rid ℤ ℝ ℝ).toLinearMap.comp (n.toIntLinearMap.baseChange ℝ)

@[simp]
theorem realWeilFunctional_realWeilClass (n : WeilDivisorClassGroup (X := X) →+ ℤ)
    (d : WeilDivisorClassGroup (X := X)) : realWeilFunctional X n (realWeilClass X d) = (n d : ℝ) := by
  simp [realWeilFunctional, realWeilClass, TensorProduct.AlgebraTensorModule.rid_tmul]

/-- The real cone spanned by classes of actual effective Weil divisors. -/
def realEffectiveWeilCone : PointedCone ℝ (RealWeilClassGroup X) :=
  PointedCone.hull ℝ {x | ∃ D : AlgebraicCycle.weilDivisors X ℤ, (∀ y, 0 ≤ D.val y) ∧
    x = realWeilClass X (QuotientAddGroup.mk' (principalWeilDivisor (X := X)).range D)}

theorem realWeilFunctional_nonneg_of_mem (n : WeilDivisorClassGroup (X := X) →+ ℤ)
    (h : ∀ D : AlgebraicCycle.weilDivisors X ℤ, (∀ y, 0 ≤ D.val y) →
      0 ≤ n (QuotientAddGroup.mk' (principalWeilDivisor (X := X)).range D))
    (x : RealWeilClassGroup X) (hx : x ∈ realEffectiveWeilCone X) :
    0 ≤ realWeilFunctional X n x := by
  let ℓ := realWeilFunctional X n
  let P : PointedCone ℝ (RealWeilClassGroup X) :=
    { carrier := {x | 0 ≤ ℓ x}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change 0 ≤ ℓ (a + b)
        rw [map_add]
        exact add_nonneg ha hb
      smul_mem' := fun a _ hx => by
        change 0 ≤ ℓ ((a : ℝ) • _)
        rw [map_smul]
        exact mul_nonneg a.property hx }
  have hP : realEffectiveWeilCone X ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨D, hD, rfl⟩
    change 0 ≤ ℓ (realWeilClass X (QuotientAddGroup.mk' (principalWeilDivisor (X := X)).range D))
    rw [realWeilFunctional_realWeilClass]
    exact_mod_cast h D hD
  exact hP hx

/-- Strict negativity excludes the closure in any topology for which
the extended functional is continuous. -/
theorem realWeilFunctional_notMem_closure (n : WeilDivisorClassGroup (X := X) →+ ℤ)
    (h : ∀ D : AlgebraicCycle.weilDivisors X ℤ, (∀ y, 0 ≤ D.val y) →
      0 ≤ n (QuotientAddGroup.mk' (principalWeilDivisor (X := X)).range D))
    [TopologicalSpace (RealWeilClassGroup X)] (hn : Continuous (realWeilFunctional X n))
    (z : RealWeilClassGroup X) (hz : realWeilFunctional X n z < 0) :
    z ∉ closure (realEffectiveWeilCone X : Set (RealWeilClassGroup X)) := by
  intro hZ
  have hClosed : IsClosed {x : RealWeilClassGroup X | 0 ≤ realWeilFunctional X n x} :=
    isClosed_le continuous_const hn
  exact (not_le_of_gt hz) (closure_minimal (fun _ hx => realWeilFunctional_nonneg_of_mem X n h _ hx) hClosed hZ)

end

end Uniruledness.AbelianCover
