import Uniruledness.AbelianCover.NormalizationCurveRationalOrders

/-!
# Principal degree of arbitrary proper integral curves in characteristic zero
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

/-- Regroup a finite-support sum by the fibers of an arbitrary map. -/
theorem finsum_over_fibers_of_finite_support {A B M : Type*} [AddCommMonoid M]
    (f : A → B) (a : A → M) (ha : (Function.support a).Finite) :
    (∑ᶠ y : B, ∑ᶠ x : f ⁻¹' {y}, a x.val) = ∑ᶠ x : A, a x := by
  classical
  let s := ha.toFinset
  let t := s.image f
  let b (y : B) := ∑ᶠ x : f ⁻¹' {y}, a x.val
  have hb : Function.support b ⊆ (t : Set B) := by
    intro y hy
    by_contra h
    have hz (x : f ⁻¹' {y}) : a x.val = 0 := by
      by_contra hne
      apply h
      have hx : x.val ∈ s := by simpa [s, Function.mem_support] using hne
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x.val,hx,x.property⟩)
    exact hy (by simp [b,hz])
  have hinner (y : B) : b y = ∑ x ∈ s with f x = y, a x := by
    let hF : (f ⁻¹' {y} ∩ Function.support a).Finite := ha.subset Set.inter_subset_right
    rw [show b y = _ from finsum_set_coe_eq_finsum_mem (f ⁻¹' {y}), finsum_mem_eq_sum a hF]
    congr 1
    ext x
    simp [s,Set.mem_inter_iff]
    exact and_comm
  change (∑ᶠ y, b y) = ∑ᶠ x, a x
  rw [finsum_eq_sum_of_support_subset b hb,
    finsum_eq_sum_of_support_subset a (s := s) (by simp [s])]
  simp_rw [hinner]
  exact Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem f hx) a

universe u

variable (K : Type u) [Field K] [IsAlgClosed K]
variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
variable (g : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType g]

/-- Over an algebraically closed field the degree of a principal
zero-cycle is the sum of its ordinary orders at closed points. -/
theorem integralCurve_principal_degree_eq_finsum
    (hDim : ∀ x : X, coheight x ≤ 1) (v : X.functionField) :
    AlgebraicCycle.degree g (rationalFunctionCycle v) = ∑ᶠ x : X, Scheme.ord v x := by
  rw [AlgebraicCycle.degree_apply]
  apply finsum_congr
  intro x
  change g.residueDegree x • Scheme.ord v x = Scheme.ord v x
  by_cases hx : x = genericPoint X
  · have hx₀ : coheight x = 0 := coheight_eq_zero.mpr
      (fun y _ => hx.symm ▸ integralScheme_le_genericPoint X y)
    rw [Scheme.ord_eq_zero_of_coheight_neq_one (hx₀ ▸ zero_ne_one) v, smul_zero]
  · rw [closedPoint_geometric_residueDegree_one K g x
      (integralCurve_nonGeneric_isClosed X hDim x hx), one_nsmul]

variable [CharZero K]

omit [LocallyOfFiniteType g] in
include K g in
set_option maxRecDepth 5120 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- An integral proper curve over an algebraically closed field of
characteristic zero has degree zero for every principal Weil divisor,
including when the curve has singularities. -/
theorem properIntegralCurve_principal_degree_zero [IsProper g]
    (hDim : ∀ x : X, coheight x ≤ 1) (v : X.functionField) :
    AlgebraicCycle.degree g (rationalFunctionCycle v) = 0 := by
  let F := X.functionField
  let N := fieldNormalization X F
  let f := fieldNormalizationMap X F
  letI : IsFinite f := finiteTypeNormalizationMap_finite K g
  letI : CompactSpace N := QuasiCompact.compactSpace_of_compactSpace f
  letI : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian f
  letI : IsNoetherian N := AlgebraicGeometry.IsNoetherian.mk
  letI : IsProper (f ≫ g) := inferInstance
  letI : LocallyOfFiniteType (f ≫ g) := inferInstance
  have hN := finiteTypeNormalization_coheight_le_one K g hDim
  obtain ⟨_,⟨U,hU,rfl⟩,hUη,_⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  letI : Nonempty U := ⟨⟨genericPoint X,hUη⟩⟩
  let E := fieldNormalizationFunctionFieldEquiv X F U hU
  let w := E.symm v
  calc
    AlgebraicCycle.degree g (rationalFunctionCycle v) = ∑ᶠ x : X, Scheme.ord v x :=
      integralCurve_principal_degree_eq_finsum K g hDim v
    _ = ∑ᶠ x : X, ∑ᶠ y : f ⁻¹' {x}, Scheme.ord w y.val :=
      finsum_congr (normalizationCurve_rational_order_sum K g hDim U hU v)
    _ = ∑ᶠ y : N, Scheme.ord w y :=
      finsum_over_fibers_of_finite_support f (Scheme.ord w) (finite_support_ord w)
    _ = AlgebraicCycle.degree (f ≫ g) (rationalFunctionCycle w) :=
      (integralCurve_principal_degree_eq_finsum K (f ≫ g) hN w).symm
    _ = 0 := properNormalCurve_principal_degree_zero K (f ≫ g) hN
      (finiteTypeNormalization_stalk_normal K g) w

end

end Uniruledness.AbelianCover
