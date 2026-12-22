import Mathlib.RingTheory.TensorProduct.Maps
import Uniruledness.AppendixA.ToricOpens
import Uniruledness.AppendixA.Polytope

/-!
# Generation of the common-face rings

The difference of the two vertices of the defining polytope is zero on
the common rays and separates the other rays. Adding a multiple of this
character gives a decomposition of every common-face character into a
sum of characters from the two maximal charts.
-/

namespace Uniruledness.AppendixA

open scoped TensorProduct

/-- The vertex whose active rays are those of the maximal chart. -/
def chartVertex (i : MaximalChart) : Ray :=
  listedVertices[i.val]'(by simpa only [listedVertices, List.length_cons, List.length_nil] using i.isLt)

theorem chartVertex_slack (i : MaximalChart) (a : Fin 6) :
    if a ∈ chartFacets i then facetSlack (chartVertex i) a = 0
    else 0 < facetSlack (chartVertex i) a := by
  fin_cases i <;> fin_cases a <;> decide

/-- The character with the given vertex coordinates. -/
def vertexCharacter (p : Ray) : Character := ![p.x, p.y, p.z]

/-- The character given by the difference of the two chart vertices. -/
def separatingCharacter (i j : MaximalChart) : Character :=
  vertexCharacter (chartVertex j) - vertexCharacter (chartVertex i)

theorem separatingCharacter_pairing (i j : MaximalChart) (a : Fin 6) :
    rayPairing a (separatingCharacter i j) = facetSlack (chartVertex j) a - facetSlack (chartVertex i) a := by
  rw [separatingCharacter, map_sub]
  simp [vertexCharacter, facetSlack, rayPairing, Ray.dot]

theorem overlapCharacter_add (i j : MaximalChart) (m : characterMonoid (chartOverlap i j)) :
    ∃ p : characterMonoid (chartFacets i), ∃ q : characterMonoid (chartFacets j),
      restrictCharacter Finset.inter_subset_left p + restrictCharacter Finset.inter_subset_right q = m := by
  let d := separatingCharacter i j
  let bound := fun a => (-(rayPairing a m)).toNat
  let n := (chartFacets i).sup bound
  have hp : (m : Character) + n • d ∈ characterMonoid (chartFacets i) := by
    intro a hai
    have hsi : facetSlack (chartVertex i) a = 0 := by simpa [hai] using chartVertex_slack i a
    have hd : rayPairing a d = facetSlack (chartVertex j) a := by
      change rayPairing a (separatingCharacter i j) = _
      rw [separatingCharacter_pairing, hsi, sub_zero]
    rw [map_add, map_nsmul, hd, nsmul_eq_mul]
    by_cases haj : a ∈ chartFacets j
    · have hj : facetSlack (chartVertex j) a = 0 := by simpa [haj] using chartVertex_slack j a
      simpa only [hj, mul_zero, add_zero] using m.property a (Finset.mem_inter.mpr ⟨hai, haj⟩)
    · have hj : 1 ≤ facetSlack (chartVertex j) a := by
        have := chartVertex_slack j a
        simp only [haj, ite_false] at this
        omega
      have hn : bound a ≤ n := Finset.le_sup (f := bound) hai
      have hprod : (n : ℤ) ≤ n * facetSlack (chartVertex j) a := by
        simpa using mul_le_mul_of_nonneg_left hj (Int.natCast_nonneg n)
      dsimp only [bound] at hn
      omega
  have hq : -(n • d) ∈ characterMonoid (chartFacets j) := by
    intro a haj
    have hsj : facetSlack (chartVertex j) a = 0 := by simpa [haj] using chartVertex_slack j a
    have hsi : 0 ≤ facetSlack (chartVertex i) a := by
      have h := chartVertex_slack i a
      split at h <;> omega
    have hd : rayPairing a d = -facetSlack (chartVertex i) a := by
      change rayPairing a (separatingCharacter i j) = _
      rw [separatingCharacter_pairing, hsj, zero_sub]
    rw [map_neg, map_nsmul, hd, smul_neg, neg_neg]
    exact nsmul_nonneg hsi _
  refine ⟨⟨_, hp⟩, ⟨_, hq⟩, Subtype.ext ?_⟩
  change (m : Character) + n • d + -(n • d) = m
  exact add_neg_cancel_right _ _

universe u
variable (R : Type u) [CommRing R]

/-- The ring map for the common face inside the product of two maximal charts. -/
noncomputable def overlapTensorMap (i j : MaximalChart) :
    ChartRing R (chartFacets i) ⊗[R] ChartRing R (chartFacets j) →ₐ[R] ChartRing R (chartOverlap i j) :=
  Algebra.TensorProduct.lift (restrictChartRing R Finset.inter_subset_left)
    (restrictChartRing R Finset.inter_subset_right) (fun _ _ => Commute.all _ _)

theorem overlapTensorMap_surjective (i j : MaximalChart) : Function.Surjective (overlapTensorMap R i j) := by
  intro z
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add z w hz hw =>
      obtain ⟨a, ha⟩ := hz
      obtain ⟨b, hb⟩ := hw
      exact ⟨a + b, by rw [map_add, ha, hb]⟩
  | single m c =>
      obtain ⟨p, q, hpq⟩ := overlapCharacter_add i j m
      refine ⟨AddMonoidAlgebra.single p c ⊗ₜ[R] AddMonoidAlgebra.single q 1, ?_⟩
      rw [overlapTensorMap, Algebra.TensorProduct.lift_tmul, restrictChartRing_single,
        restrictChartRing_single, AddMonoidAlgebra.single_mul_single, hpq, mul_one]

end Uniruledness.AppendixA
