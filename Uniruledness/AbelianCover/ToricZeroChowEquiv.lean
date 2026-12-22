import Uniruledness.AbelianCover.ToricZeroChowPointEquivalence

/-!
# The full geometric zero-cycle Chow group of the toric scheme is ℤ
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA Classical
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance zeroChowEquivIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance zeroChowEquivProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance zeroChowEquivNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

/-- A finite zero-cycle is the sum of point cycles weighted by its
ordinary integer coefficients. -/
theorem geometricZeroCycle_decomposition (X : Scheme.{u}) [CompactSpace X]
    (D : geometricZeroCycles X) :
    let s := D.val.finite_support.toFinset
    ∑ x ∈ s.attach, D.val x.val • geometricPointCycle X x.val
      (D.property x.val (by
        have h := x.property
        exact (Set.Finite.mem_toFinset _).mp h)) = D := by
  classical
  let s := D.val.finite_support.toFinset
  let P (x : s) : geometricZeroCycles X :=
    geometricPointCycle X x.val (D.property x.val ((Set.Finite.mem_toFinset _).mp x.property))
  change ∑ x ∈ s.attach, D.val x.val • P x = D
  apply Subtype.ext
  change (geometricZeroCycles X).subtype (∑ x ∈ s.attach, D.val x.val • P x) = D.val
  rw [map_sum]
  simp only [map_zsmul]
  have hPoint (x : s) : D.val x.val • (geometricZeroCycles X).subtype (P x) =
      Function.locallyFinsuppWithin.single x.val (D.val x.val) := by
    ext y
    change (D.val x.val • Function.locallyFinsuppWithin.single x.val (1 : ℤ)) y = _
    simp only [Function.locallyFinsuppWithin.coe_zsmul,Pi.smul_apply,Function.locallyFinsuppWithin.single_apply]
    by_cases h : y = x.val <;> simp [h]
  simp_rw [hPoint]
  exact (Finset.sum_attach s (fun x => (Function.locallyFinsuppWithin.single x (D.val x) : AlgebraicCycle X ℤ))).trans
    (Function.locallyFinsuppWithin.sum_apply_smul_single_eq_self_on_univ D.val.finite_support)

private def fixedBaseClass : ToricZeroChowGroup K :=
  toricZeroChowClass K
    (geometricPointCycle _ (toricFixedPoint K 0) (toricFixedPoint_isClosed K 0))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the full geometric Chow quotient every zero-cycle is its
degree times the chosen class of a fixed point. -/
theorem toricZeroChowClass_eq_degree_smul (D : geometricZeroCycles (toricScheme K)) :
    toricZeroChowClass K D = AlgebraicCycle.degree (toricStructureMap K) D.val • fixedBaseClass K := by
  classical
  let s := D.val.finite_support.toFinset
  let P (x : s) : geometricZeroCycles (toricScheme K) :=
    geometricPointCycle _ x.val (D.property x.val ((Set.Finite.mem_toFinset _).mp x.property))
  have hD : ∑ x ∈ s.attach, D.val x.val • P x = D :=
    geometricZeroCycle_decomposition _ D
  have hP (x : s) : toricZeroChowClass K (P x) = fixedBaseClass K :=
    toricClosedPointChowClass_eq_fixed K x.val _
  have hSum : ∑ x ∈ s.attach, D.val x.val =
      AlgebraicCycle.degree (toricStructureMap K) D.val := by
    rw [geometricZeroCycle_degree_eq_finsum K (toricStructureMap K) D.val D.property,
      Finset.sum_attach]
    exact (finsum_eq_sum_of_support_subset _ (s := s) (by simp [s,Function.locallyFinsuppWithin.support])).symm
  calc
    toricZeroChowClass K D = toricZeroChowClass K (∑ x ∈ s.attach, D.val x.val • P x) :=
      congrArg (toricZeroChowClass K) hD.symm
    _ = ∑ x ∈ s.attach, D.val x.val • fixedBaseClass K := by
      rw [map_sum]
      simp_rw [map_zsmul,hP]
    _ = (∑ x ∈ s.attach, D.val x.val) • fixedBaseClass K := Finset.sum_smul.symm
    _ = _ := congrArg (· • fixedBaseClass K) hSum

/-- Degree is also injective on the full geometric zero-cycle Chow group. -/
theorem toricZeroChowDegree_injective : Function.Injective (toricZeroChowDegree K) := by
  intro a b hab
  obtain ⟨A,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨B,rfl⟩ := QuotientAddGroup.mk'_surjective _ b
  change toricZeroChowDegree K (toricZeroChowClass K A) =
    toricZeroChowDegree K (toricZeroChowClass K B) at hab
  change toricZeroChowClass K A = toricZeroChowClass K B
  rw [toricZeroChowDegree_class,toricZeroChowDegree_class] at hab
  rw [toricZeroChowClass_eq_degree_smul,toricZeroChowClass_eq_degree_smul,hab]

/-- The degree isomorphism of the entire geometric Chow group of
zero-cycles, with no restriction to torus-invariant points or
torus-invariant rational equivalences. -/
def toricZeroChowDegreeEquiv : ToricZeroChowGroup K ≃+ ℤ :=
  AddEquiv.ofBijective (toricZeroChowDegree K)
    ⟨toricZeroChowDegree_injective K,toricZeroChowDegree_surjective K⟩

end

end Uniruledness.AbelianCover
