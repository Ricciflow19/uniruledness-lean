import Uniruledness.AbelianCover.ToricRealSignInvolution
import Uniruledness.AbelianCover.ToricBranchComplementAffineFundamentalGroup
import Uniruledness.AbelianCover.ToricComplexOverlapEvaluation

/-!
# Integral monomial transitions on real toric overlaps, including their boundary
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Set Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev U := Fin 3 → ℝ

private theorem zpow_add_of_nonneg_or_ne_zero {G : Type*} [CommGroupWithZero G] (x : G)
    (a b : ℤ) (h : x ≠ 0 ∨ (0 ≤ a ∧ 0 ≤ b)) : x ^ (a + b) = x ^ a * x ^ b := by
  rcases h with hx | ⟨ha, hb⟩
  · exact zpow_add₀ hx a b
  · lift a to ℕ using ha
    lift b to ℕ using hb
    rw [← Int.natCast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]

private def toricBoundaryCharacterMonomial (i : MaximalChart) (z : V) {s : Finset (Fin 6)}
    (hs : s ⊆ chartFacets i) (hz : ∀ k, chartFacet i k ∉ s → z k ≠ 0) :
    Multiplicative (characterMonoid s) →* ℂ where
  toFun m := ∏ k, z k ^ chartCoordinates i m.toAdd.val k
  map_one' := by simp [chartCoordinates]
  map_mul' a b := by
    change (∏ k, z k ^ chartCoordinates i (a.toAdd.val + b.toAdd.val) k) = _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    have h := zpow_add_of_nonneg_or_ne_zero (z k) (chartCoordinates i a.toAdd.val k)
      (chartCoordinates i b.toAdd.val k) ?_
    · simpa only [chartCoordinates, map_add] using h
    · by_cases hk : chartFacet i k ∈ s
      · exact Or.inr ⟨a.toAdd.property _ hk, b.toAdd.property _ hk⟩
      · exact Or.inl (hz k hk)

private def toricBoundaryCharacterEvaluation (i : MaximalChart) (z : V) {s : Finset (Fin 6)}
    (hs : s ⊆ chartFacets i) (hz : ∀ k, chartFacet i k ∉ s → z k ≠ 0) : ChartRing ℂ s →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℂ) (toricBoundaryCharacterMonomial i z hs hz) (fun _ _ => mul_comm _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem toricBoundaryCharacterEvaluation_single (i : MaximalChart) (z : V) {s : Finset (Fin 6)}
    (hs : s ⊆ chartFacets i) (hz : ∀ k, chartFacet i k ∉ s → z k ≠ 0)
    (m : characterMonoid s) (a : ℂ) :
    toricBoundaryCharacterEvaluation i z hs hz (AddMonoidAlgebra.single m a) =
      a * ∏ k, z k ^ chartCoordinates i m.val k :=
  AddMonoidAlgebra.liftNCRingHom_single (RingHom.id ℂ) (toricBoundaryCharacterMonomial i z hs hz) (fun _ _ => mul_comm _ _) m a

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Common-face character evaluation is the prescribed Laurent monomial
whenever only coordinates of rays omitted from the shared face are nonzero. -/
theorem toricComplexFaceEvaluation_single_on_overlap (i : MaximalChart) {s : Finset (Fin 6)}
    (hi : s ⊆ chartFacets i) (z : V) (hz : ∀ k, chartFacet i k ∉ s → z k ≠ 0)
    (e : ChartRing ℂ s →+* ℂ) (he : e.comp (restrictChartRing ℂ hi).toRingHom = toricComplexChartEvaluation i z)
    (m : characterMonoid s) (a : ℂ) : e (AddMonoidAlgebra.single m a) = a * ∏ k, z k ^ chartCoordinates i m.val k := by
  let r := restrictChartRing ℂ hi
  let d := faceMonomial ℂ (Finset.Subset.rfl : chartFacets i ⊆ chartFacets i) s
  let f := toricBoundaryCharacterEvaluation i z hi hz
  letI := r.toRingHom.toAlgebra
  letI : IsLocalization.Away d (ChartRing ℂ s) :=
    faceIsLocalization ℂ (Finset.Subset.rfl : chartFacets i ⊆ chartFacets i) hi
  have hSingle (t : characterMonoid (chartFacets i)) (c : ℂ) :
      f (r (AddMonoidAlgebra.single t c)) = toricComplexChartEvaluation i z (AddMonoidAlgebra.single t c) := by
    rw [restrictChartRing_single, toricBoundaryCharacterEvaluation_single]
    change c * (∏ k, z k ^ chartCoordinates i t.val k) =
      MvPolynomial.aeval (R := ℂ) z (maximalChartRingEquiv ℂ i (AddMonoidAlgebra.single t c))
    rw [maximalChartRingEquiv_single, MvPolynomial.aeval_monomial, Algebra.algebraMap_self_apply,
      Finsupp.prod_fintype _ _ (fun k => pow_zero (z k))]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    have hInt : (chartNatCoordinates i t k : ℤ) = chartCoordinates i t.val k := Int.toNat_of_nonneg
      (t.property _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))
    change z k ^ chartCoordinates i t.val k = z k ^ chartNatCoordinates i t k
    rw [← hInt, zpow_natCast]
  have hF : f.comp r.toRingHom = toricComplexChartEvaluation i z :=
    AddMonoidAlgebra.ringHom_ext (hSingle 0) (fun t => hSingle t 1)
  have hE : e = f := IsLocalization.ringHom_ext (Submonoid.powers d) (he.trans hF.symm)
  rw [hE]
  exact toricBoundaryCharacterEvaluation_single i z hi hz m a

/-- On any complex vertex overlap the coordinate transformation is the integral Laurent monomial,
even when some of the shared-ray coordinates vanish. -/
theorem toricComplexVertexMap_overlap_monomial (i j : MaximalChart) (z w : V)
    (h : toricComplexVertexMap i z = toricComplexVertexMap j w) (b : Fin 3) :
    w b = ∏ k, z k ^ chartCoordinates i (dualCharacter j b) k := by
  have hO := (toricComplexVertexMap_mem_other_range_iff i j z).mp ⟨w, h.symm⟩
  obtain ⟨e, h₁, h₂⟩ := toricComplexVertexMap_exists_overlapEvaluation i j z w h
  have hz (k : Fin 3) (hk : chartFacet i k ∉ chartOverlap i j) : z k ≠ 0 := by
    apply hO k
    intro hJ
    exact hk (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, hJ⟩)
  let r := restrictChartRing ℂ (Finset.inter_subset_right : chartOverlap i j ⊆ chartFacets j)
  have hValue := DFunLike.congr_fun h₂ (chartCoordinateMonomial ℂ j b)
  change e (r (chartCoordinateMonomial ℂ j b)) =
    MvPolynomial.aeval w (maximalChartRingEquiv ℂ j (chartCoordinateMonomial ℂ j b)) at hValue
  rw [maximalChartRingEquiv_coordinateMonomial, MvPolynomial.aeval_X] at hValue
  rw [← hValue, chartCoordinateMonomial, restrictChartRing_single,
    toricComplexFaceEvaluation_single_on_overlap i Finset.inter_subset_left z hz e h₁, one_mul]
  rfl

/-- Exact real vertex transitions including the zero normal coordinates. -/
theorem toricRealVertexMap_overlap_monomial (i j : MaximalChart) (z w : U)
    (h : toricRealVertexMap i z = toricRealVertexMap j w) (b : Fin 3) :
    w b = ∏ k, z k ^ chartCoordinates i (dualCharacter j b) k := by
  apply Complex.ofReal_injective
  have hC := toricComplexVertexMap_overlap_monomial i j (realToricCoordinateInclusion z)
    (realToricCoordinateInclusion w) (congrArg Subtype.val h) b
  simpa only [realToricCoordinateInclusion_apply, Complex.ofReal_prod, Complex.ofReal_zpow] using hC

/-- Along a shared ray, the corresponding base-coordinate changes are independent
of the normal coordinate, and the normal-coordinate change is linear in that coordinate. -/
theorem toricRealVertexMap_overlap_sharedRay (i j : MaximalChart) (z w : U)
    (h : toricRealVertexMap i z = toricRealVertexMap j w) {k l : Fin 3}
    (hRay : chartFacet i k = chartFacet j l) (b : Fin 3) :
    w b = (if b = l then z k else 1) *
      ∏ m ∈ Finset.univ.erase k, z m ^ chartCoordinates i (dualCharacter j b) m := by
  rw [toricRealVertexMap_overlap_monomial i j z w h b, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hExp : chartCoordinates i (dualCharacter j b) k = if b = l then 1 else 0 := by
    change rayPairing (chartFacet i k) (dualCharacter j b) = _
    rw [hRay, dualCharacter_pairing]
  rw [hExp]
  by_cases hb : b = l <;> simp [hb]

end

end Uniruledness.AbelianCover
