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

theorem exteriorCovectorPair_square_zero (a b : M) : exteriorCovectorPair a b ^ 2 = 0 := by
  unfold exteriorCovectorPair
  rw [pow_two, ExteriorAlgebra.ιMulti_mul_ιMulti]
  apply ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
  intro h
  have hNe : (0 : Fin (2 + 2)) ≠ 2 := by decide
  apply hNe
  apply h
  rfl

theorem exteriorCovectorPair_commute (a b c d : M) :
    Commute (exteriorCovectorPair a b) (exteriorCovectorPair c d) := by
  have h := ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm (R := ℝ) ![a, b] ![c, d]
  have hSign : (-1 : ℤˣ) ^ (2 * 2 : ℕ) = 1 := by decide
  rw [hSign, one_smul] at h
  exact h

private def diagonalExteriorSubalgebra (a b : I → M) : Subalgebra ℝ (ExteriorAlgebra ℝ M) :=
  Algebra.adjoin ℝ (Set.range (fun i => exteriorCovectorPair (a i) (b i)))

local instance diagonalExteriorSubalgebra_commutative (a b : I → M) :
    IsMulCommutative (diagonalExteriorSubalgebra a b) :=
  Algebra.isMulCommutative_adjoin ℝ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact exteriorCovectorPair_commute (a i) (b i) (a j) (b j))

private def diagonalExteriorPair (a b : I → M) (i : I) : diagonalExteriorSubalgebra a b :=
  ⟨exteriorCovectorPair (a i) (b i), Algebra.subset_adjoin (Set.mem_range_self i)⟩

/-- The top power of a sum of exterior covector pairs is the ordered
product of the pairs times the factorial of their number. -/
theorem exteriorDiagonalWedge_pow_eq_list_pairs {n : ℕ} (a b : Fin n → M) :
    (∑ i, exteriorCovectorPair (a i) (b i)) ^ n =
      n.factorial • (List.ofFn fun i => exteriorCovectorPair (a i) (b i)).prod := by
  let A := diagonalExteriorSubalgebra a b
  letI : CommRing A :=
    { (inferInstance : Ring A) with mul_comm := fun x y => Subtype.ext (setLike_mul_comm x.property y.property) }
  let u (i : Fin n) : A := diagonalExteriorPair a b i
  have hZero (i : Fin n) : u i ^ 2 = 0 := by
    apply Subtype.ext
    change exteriorCovectorPair (a i) (b i) ^ 2 = 0
    exact exteriorCovectorPair_square_zero _ _
  have h : (∑ i, u i) ^ n = n.factorial • (List.ofFn u).prod := by
    simpa only [Finset.card_univ, Fintype.card_fin, List.prod_ofFn] using
      (sum_squareZero_pow_card Finset.univ u hZero).1
  have hu (i : Fin n) : A.val (u i) = exteriorCovectorPair (a i) (b i) := rfl
  have hu' : (A.val : A → ExteriorAlgebra ℝ M) ∘ u =
      fun i => exteriorCovectorPair (a i) (b i) := funext hu
  simpa only [map_pow, map_sum, map_nsmul, map_list_prod, List.map_ofFn, hu, hu'] using
    congrArg A.val h

/-- The degree immediately above the top diagonal exterior power vanishes. -/
theorem exteriorDiagonalWedge_pow_card_succ_eq_zero (s : Finset I) (a b : I → M) (w : I → ℝ) :
    (∑ i ∈ s, algebraMap ℝ (ExteriorAlgebra ℝ M) (w i) * exteriorCovectorPair (a i) (b i)) ^
      (s.card + 1) = 0 := by
  let A := diagonalExteriorSubalgebra a b
  letI : CommRing A :=
    { (inferInstance : Ring A) with mul_comm := fun x y => Subtype.ext (setLike_mul_comm x.property y.property) }
  let u (i : I) : A := algebraMap ℝ A (w i) * diagonalExteriorPair a b i
  have hZero (i : I) : u i ^ 2 = 0 := by
    apply Subtype.ext
    change (algebraMap ℝ (ExteriorAlgebra ℝ M) (w i) * exteriorCovectorPair (a i) (b i)) ^ 2 = 0
    have hc : Commute (algebraMap ℝ (ExteriorAlgebra ℝ M) (w i))
        (exteriorCovectorPair (a i) (b i)) := Algebra.commutes (w i) _
    rw [hc.mul_pow, exteriorCovectorPair_square_zero, mul_zero]
  have hu (i : I) : A.val (u i) =
      algebraMap ℝ (ExteriorAlgebra ℝ M) (w i) * exteriorCovectorPair (a i) (b i) := rfl
  have h := congrArg A.val (sum_squareZero_pow_card s u hZero).2
  simpa only [map_pow, map_sum, map_zero, hu] using h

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
  let A := diagonalExteriorSubalgebra a b
  letI : CommRing A :=
    { (inferInstance : Ring A) with
      mul_comm := fun x y => Subtype.ext (setLike_mul_comm x.property y.property) }
  let u (i : I) : A := diagonalExteriorPair a b i
  have hZero (i : I) : u i ^ 2 = 0 := Subtype.ext (exteriorCovectorPair_square_zero (a i) (b i))
  have hv (i : I) : A.val (u i) = exteriorCovectorPair (a i) (b i) := rfl
  have h := congrArg A.val (diagonalWedge_relativeTrace s u w r hs hZero hW)
  simpa only [map_nsmul, map_mul, map_pow, map_sum, AlgHom.commutes, hv] using h

end

end Uniruledness.AbelianCover
