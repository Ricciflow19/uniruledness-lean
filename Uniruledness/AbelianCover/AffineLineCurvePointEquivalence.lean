import Uniruledness.AbelianCover.AffineLineCurveNormalization
import Uniruledness.AbelianCover.WallAffinePointPrincipalDivisor

/-!
# The affine points zero and one are rationally equivalent in any
integral proper completion of their affine line
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA Classical
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
variable (g : X ⟶ Spec (CommRingCat.of K)) [IsProper g]
variable (i : Spec (CommRingCat.of (Polynomial K)) ⟶ X) [IsOpenImmersion i]

local instance affineLinePointWallIntegral : IsIntegral (wallCurve K 0) := wallCurve_isIntegral K 0
local instance affineLinePointWallNoetherian : IsNoetherian (wallCurve K 0) := by
  letI := wallStructureMap_locallyOfFiniteType K 0
  letI := LocallyOfFiniteType.isLocallyNoetherian (wallStructureMap K 0)
  letI := wallCurve_compactSpace K 0
  exact AlgebraicGeometry.IsNoetherian.mk

/-- An indicator of a single point contributes once exactly in the
fiber over its image. -/
theorem sum_finite_fiber_point_indicator {A B : Type*} (f : A → B) (x : B) (a : A)
    [Fintype (f ⁻¹' {x})] :
    (∑ y : f ⁻¹' {x}, (if y.val = a then (1 : ℤ) else 0)) =
      (if x = f a then 1 else 0) := by
  classical
  by_cases h : f a = x
  · let b : f ⁻¹' {x} := ⟨a,h⟩
    have he (y : f ⁻¹' {x}) : y.val = a ↔ y = b :=
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    simp [he,h]
  · have he (y : f ⁻¹' {x}) : y.val ≠ a :=
      fun h' => h (h' ▸ y.property)
    simp [he,Ne.symm h]

set_option maxRecDepth 5120 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The principal divisor of t/(t-1) on any proper integral curve
containing the affine t-line is the difference of its zero and one
point cycles, even if the compactification is singular. -/
theorem affineLineCurve_principal_zero_one_divisor
    (hi : i ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))) (x : X) :
    let t := affineChartFunctionFieldMap i Polynomial.X
    Scheme.ord (t/(t-1)) x =
      (if x = i (wallChartOrigin K) then 1 else 0) -
      (if x = i (affineLineOne K) then 1 else 0) := by
  classical
  let F := X.functionField
  let N := fieldNormalization X F
  let n := fieldNormalizationMap X F
  letI : IsFinite n := finiteTypeNormalizationMap_finite K g
  letI : Surjective n := ⟨fieldNormalizationMap_surjective X F⟩
  letI : CompactSpace N := QuasiCompact.compactSpace_of_compactSpace n
  letI : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian n
  letI : IsNoetherian N := AlgebraicGeometry.IsNoetherian.mk
  have hDim := integralFiniteTypeScheme_coheight_le_one_of_affineLine K g i hi
  obtain ⟨e,hbase,hinc,hparam⟩ := affineLineCurve_normalization_projectiveLine K g i hi
  let U := i ''ᵁ ⊤
  let hU : IsAffineOpen U := finiteChartTargetOpen_isAffine i
  letI : Nonempty U := finiteChartTargetOpen_nonempty i
  let E := fieldNormalizationFunctionFieldEquiv X F U hU
  let t := affineChartFunctionFieldMap i Polynomial.X
  let v := t / (t-1)
  let w : (wallCurve K 0).functionField := wallRationalParameter K 0
  let w₁ := w / (w-1)
  have hE (r : F) : E (dominantFunctionFieldMap n r) = r :=
    DFunLike.congr_fun (normalizationFunctionFieldEquiv_comp_dominantMap_self X U hU) r
  have hEv : E.symm v = dominantFunctionFieldMap n v := by
    apply E.injective
    rw [E.apply_symm_apply,hE]
  have hpv : dominantFunctionFieldMap e.hom w₁ = E.symm v := by
    rw [hEv]
    change dominantFunctionFieldMap e.hom (w/(w-1)) = dominantFunctionFieldMap n (t/(t-1))
    rw [map_div₀,map_div₀,map_sub,map_sub,map_one,map_one]
    rw [show dominantFunctionFieldMap e.hom w = dominantFunctionFieldMap n t from hparam]
  let y₀ := e.inv (wallAffineChart K 0 0 (wallChartOrigin K))
  let y₁ := e.inv (wallAffineChart K 0 0 (affineLineOne K))
  have hzero : n y₀ = i (wallChartOrigin K) :=
    congrArg (fun f : Spec (CommRingCat.of (Polynomial K)) ⟶ X => f (wallChartOrigin K)) hinc
  have hone : n y₁ = i (affineLineOne K) :=
    congrArg (fun f : Spec (CommRingCat.of (Polynomial K)) ⟶ X => f (affineLineOne K)) hinc
  have hEq₀ (y : N) : e.hom y = wallAffineChart K 0 0 (wallChartOrigin K) ↔ y = y₀ := by
    rw [← show e.hom y₀ = wallAffineChart K 0 0 (wallChartOrigin K) from
      congrArg (fun f : wallCurve K 0 ⟶ wallCurve K 0 => f (wallAffineChart K 0 0 (wallChartOrigin K))) e.inv_hom_id]
    exact e.hom.isOpenEmbedding.injective.eq_iff
  have hEq₁ (y : N) : e.hom y = wallAffineChart K 0 0 (affineLineOne K) ↔ y = y₁ := by
    rw [← show e.hom y₁ = wallAffineChart K 0 0 (affineLineOne K) from
      congrArg (fun f : wallCurve K 0 ⟶ wallCurve K 0 => f (wallAffineChart K 0 0 (affineLineOne K))) e.inv_hom_id]
    exact e.hom.isOpenEmbedding.injective.eq_iff
  have hOrd (y : N) : Scheme.ord (E.symm v) y =
      (if y = y₀ then 1 else 0) - (if y = y₁ then 1 else 0) := by
    rw [← hpv,schemeOrder_iso_pullback e.hom,wallParameter_zero_one_divisor]
    simp only [hEq₀,hEq₁]
  change Scheme.ord v x = _
  rw [normalizationCurve_rational_order_sum K g hDim U hU v x]
  change (∑ᶠ y : n ⁻¹' {x}, Scheme.ord (E.symm v) y.val) = _
  simp_rw [hOrd]
  letI : Finite (n ⁻¹' {x}) := (n.finite_preimage_singleton x).to_subtype
  letI : Fintype (n ⁻¹' {x}) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype,Finset.sum_sub_distrib,sum_finite_fiber_point_indicator,
    sum_finite_fiber_point_indicator,hzero,hone]

end

end Uniruledness.AbelianCover
