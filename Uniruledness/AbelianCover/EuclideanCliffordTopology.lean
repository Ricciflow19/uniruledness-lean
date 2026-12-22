import Uniruledness.AbelianCover.CliffordSpinReflectionLifts
import Uniruledness.AbelianCover.CliffordSquarefreeSpan
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Data.Set.Finite.List
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The finite-dimensional topology on a Euclidean Clifford
algebra and continuity of its operations. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Set
open scoped InnerProductSpace

noncomputable section

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev A := CliffordAlgebra (negativeInnerProductForm E)

/-- Squarefree words in a finite orthonormal basis give a finite
spanning set of the Clifford algebra. -/
theorem euclideanClifford_finiteDimensional : FiniteDimensional ℝ (A E) := by
  let B := stdOrthonormalBasis ℝ E
  let Q := negativeInnerProductForm E
  have hNorm (i) : Q (B i) = -1 := by simp [Q, B.norm_eq_one]
  have hOrth : Pairwise fun i j => Q.IsOrtho (B i) (B j) := by
    intro i j hij
    rw [QuadraticMap.isOrtho_def, negativeInnerProductForm_apply, negativeInnerProductForm_apply,
      negativeInnerProductForm_apply, norm_add_sq_real, B.orthonormal.inner_eq_zero hij]
    ring
  let S : Set (A E) := {x | ∃ l, l.Nodup ∧ cliffordBasisWord Q B.toBasis l = x}
  have hS : S.Finite := by
    apply ((List.finite_length_le _ (Module.finrank ℝ E)).image
      (cliffordBasisWord Q B.toBasis)).subset
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨l, ?_, rfl⟩
    change l.length ≤ Module.finrank ℝ E
    simpa only [Fintype.card_fin] using hl.length_le_card
  exact Module.finite_def.mpr (Submodule.fg_def.mpr
    ⟨S, hS, cliffordSquarefreeWords_span_eq_top Q B.toBasis hNorm hOrth⟩)

local instance euclideanCliffordTopologyFiniteDimensional : FiniteDimensional ℝ (A E) := euclideanClifford_finiteDimensional E

/-- Give the Clifford algebra the Euclidean vector-space topology
using coordinates in its finite basis. -/
@[instance_reducible]
def euclideanCliffordNormedGroup : NormedAddCommGroup (A E) :=
  let C := (Module.finBasis ℝ (A E)).equivFun
  NormedAddCommGroup.induced _ _ C C.injective


/-- The coordinate norm is compatible with the real scalar action. -/
@[instance_reducible]
def euclideanCliffordNormedSpace :
    letI := euclideanCliffordNormedGroup E
    NormedSpace ℝ (A E) :=
  NormedSpace.induced ℝ (A E) _ (Module.finBasis ℝ (A E)).equivFun


local instance euclideanCliffordTopologyNormedGroup : NormedAddCommGroup (A E) := euclideanCliffordNormedGroup E
local instance euclideanCliffordTopologyNormedSpace : NormedSpace ℝ (A E) := euclideanCliffordNormedSpace E

/-- Clifford multiplication is continuous for the vector-space
topology. -/
theorem euclideanClifford_continuousMul : ContinuousMul (A E) := by
  let m : A E →ₗ[ℝ] (A E →L[ℝ] A E) :=
    (LinearMap.toContinuousLinearMap.toLinearMap).comp (LinearMap.mul ℝ (A E))
  exact ⟨(m.continuous_of_finiteDimensional.comp continuous_fst).clm_apply continuous_snd⟩

/-- Clifford star is continuous for the vector-space topology. -/
theorem euclideanClifford_continuousStar : ContinuousStar (A E) := by
  let S : A E →ₗ[ℝ] A E :=
    { toFun := star
      map_add' := star_add
      map_smul' := CliffordAlgebra.star_smul }
  exact ⟨S.continuous_of_finiteDimensional⟩

end

end Uniruledness.AbelianCover
