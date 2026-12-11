import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Uniruledness.AbelianCover.DiagonalWedgeTrace

/-!
# The mixed trace identity in the exterior algebra
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {I M : Type*} [DecidableEq I] [AddCommGroup M] [Module ℝ M]

/-- The exterior product of the two members of a covector pair. -/
def exteriorCovectorPair (a b : M) : ExteriorAlgebra ℝ M :=
  ExteriorAlgebra.ιMulti ℝ 2 ![a, b]

private theorem exteriorCovectorPair_square_zero (a b : M) : exteriorCovectorPair a b ^ 2 = 0 := by
  unfold exteriorCovectorPair
  rw [pow_two, ExteriorAlgebra.ιMulti_mul_ιMulti]
  apply ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
  intro h
  have hNe : (0 : Fin (2 + 2)) ≠ 2 := by decide
  apply hNe
  apply h
  rfl

private theorem exteriorCovectorPair_commute (a b c d : M) :
    Commute (exteriorCovectorPair a b) (exteriorCovectorPair c d) := by
  have h := ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm (R := ℝ) ![a, b] ![c, d]
  have hSign : (-1 : ℤˣ) ^ (2 * 2 : ℕ) = 1 := by decide
  rw [hSign, one_smul] at h
  exact h

/-- The relative trace identity holds for wedges of the actual
exterior covector pairs, using the commutative subalgebra that they
generate. -/
theorem exteriorDiagonalWedge_relativeTrace (s : Finset I) (a b : I → M) (w r : I → ℝ)
    (hs : s.Nonempty) (hW : ∀ i ∈ s, w i ≠ 0) :
    let v (i : I) := exteriorCovectorPair (a i) (b i)
    s.card • ((∑ i ∈ s, algebraMap ℝ (ExteriorAlgebra ℝ M) (r i) * v i) *
        (∑ i ∈ s, algebraMap ℝ (ExteriorAlgebra ℝ M) (w i) * v i) ^ (s.card - 1)) =
      algebraMap ℝ (ExteriorAlgebra ℝ M) (∑ i ∈ s, r i / w i) *
        (∑ i ∈ s, algebraMap ℝ (ExteriorAlgebra ℝ M) (w i) * v i) ^ s.card := by
  let v (i : I) := exteriorCovectorPair (a i) (b i)
  let A := Algebra.adjoin ℝ (Set.range v)
  letI : IsMulCommutative A := Algebra.isMulCommutative_adjoin ℝ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact exteriorCovectorPair_commute (a i) (b i) (a j) (b j))
  letI : CommRing A :=
    { (inferInstance : Ring A) with
      mul_comm := fun x y => Subtype.ext (setLike_mul_comm x.property y.property) }
  let u (i : I) : A := ⟨v i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have hZero (i : I) : u i ^ 2 = 0 := Subtype.ext (exteriorCovectorPair_square_zero (a i) (b i))
  have hv (i : I) : A.val (u i) = exteriorCovectorPair (a i) (b i) := rfl
  have h := congrArg A.val (diagonalWedge_relativeTrace s u w r hs hZero hW)
  simpa only [map_nsmul, map_mul, map_pow, map_sum, AlgHom.commutes, hv] using h

end

end Uniruledness.AbelianCover
