import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# A residue sequence for independent coordinate equations
-/

namespace Uniruledness.AbelianCover

variable {A ι : Type*} [CommRing A]

noncomputable def diagonalEquationMap (x : ι → A) : (ι → A) →ₗ[A] (ι → A) :=
  LinearMap.pi fun j => x j • LinearMap.proj j

noncomputable def diagonalResidueMap (x : ι → A) :
    (ι → A) →ₗ[A] (∀ j, A ⧸ Ideal.span {x j}) :=
  LinearMap.pi fun j => (Ideal.Quotient.mkₐ A (Ideal.span {x j})).toLinearMap.comp (LinearMap.proj j)

@[simp]
theorem diagonalEquationMap_apply (x v : ι → A) (j : ι) :
    diagonalEquationMap x v j = x j * v j :=
  rfl

@[simp]
theorem diagonalResidueMap_apply (x v : ι → A) (j : ι) :
    diagonalResidueMap x v j = Ideal.Quotient.mk (Ideal.span {x j}) (v j) :=
  rfl

theorem diagonalResidueMap_surjective (x : ι → A) : Function.Surjective (diagonalResidueMap x) := by
  intro y
  choose v hv using fun j => Ideal.Quotient.mk_surjective (y j)
  exact ⟨v, funext hv⟩

theorem diagonalResidue_exact (x : ι → A) :
    Function.Exact (diagonalEquationMap x) (diagonalResidueMap x) := by
  intro v
  change diagonalResidueMap x v = 0 ↔ ∃ t, diagonalEquationMap x t = v
  constructor
  · intro h
    have hDiv (j : ι) : x j ∣ v j := by
      have hZero := congrFun h j
      rw [diagonalResidueMap_apply] at hZero
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hZero)
    choose t ht using hDiv
    refine ⟨t, funext (fun j => ?_)⟩
    rw [diagonalEquationMap_apply, ht]
  · rintro ⟨t, rfl⟩
    funext j
    rw [diagonalResidueMap_apply, diagonalEquationMap_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨t j, rfl⟩)

theorem diagonalEquationMap_injective [IsDomain A] (x : ι → A) (hx : ∀ j, x j ≠ 0) :
    Function.Injective (diagonalEquationMap x) := by
  intro v w h
  funext j
  have hj := congrFun h j
  rw [diagonalEquationMap_apply, diagonalEquationMap_apply] at hj
  exact mul_left_cancel₀ (hx j) hj

end Uniruledness.AbelianCover
