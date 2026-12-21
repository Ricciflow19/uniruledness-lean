import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Uniruledness.AppendixA.AffineChartVanishingOrders
import Uniruledness.AppendixA.PrincipalWeilDivisors
import Uniruledness.AppendixA.WallCurveProper
import Uniruledness.AppendixA.WallLineBundleDegree

/-!
# The principal divisor joining the two endpoints of a wall curve
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory LaurentPolynomial Order

universe u

variable (K : Type u) [Field K]

local instance wallPrincipal_integral (w : WallIndex) :
    IsIntegral (wallCurve K w) := wallCurve_isIntegral K w

local instance wallPrincipal_noetherian (w : WallIndex) : IsNoetherian (wallCurve K w) := by
  let _ := wallStructureMap_locallyOfFiniteType K w
  let _ := LocallyOfFiniteType.isLocallyNoetherian (wallStructureMap K w)
  let _ := wallCurve_compactSpace K w
  exact AlgebraicGeometry.IsNoetherian.mk

local instance wallPrincipal_chartImmersion (w : WallIndex) (e : Fin 2) :
    IsOpenImmersion (wallAffineChart K w e) := wallAffineChart_isOpenImmersion K w e

/-- The origin of the affine line in either wall chart. -/
noncomputable def wallChartOrigin : Spec (CommRingCat.of (Polynomial K)) :=
  ⟨Ideal.span {Polynomial.X}, (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩

/-- The two origins give the two fixed points of the wall curve. -/
noncomputable def wallEndpoint (w : WallIndex) (e : Fin 2) : wallCurve K w :=
  wallAffineChart K w e (wallChartOrigin K)

private theorem wallChartOrigin_coheight : coheight (wallChartOrigin K) = 1 := by
  refine (idealHeight_eq_coheight _ (wallChartOrigin K)).symm.trans ?_
  exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero) (Polynomial.prime_X (R := K)).not_isUnit

set_option backward.isDefEq.respectTransparency false in
private theorem wallChartCoordinate_nonzero (w : WallIndex) (e : Fin 2) :
    affineChartFunctionFieldMap (wallAffineChart K w e) Polynomial.X ≠ 0 := by
  let f := wallAffineChart K w e
  intro h
  exact Polynomial.X_ne_zero (affineChartFunctionFieldMap_injective f
    (h.trans (affineChartFunctionFieldMap f).hom.map_zero.symm))

/-- The coordinate on the first chart, regarded as an invertible rational function. -/
noncomputable def wallRationalParameter (w : WallIndex) : (wallCurve K w).functionFieldˣ :=
  Units.mk0 (affineChartFunctionFieldMap (wallAffineChart K w 0) Polynomial.X)
    (wallChartCoordinate_nonzero K w 0)

set_option backward.isDefEq.respectTransparency false in
/-- The two affine-chart parameters are reciprocal in the actual function field. -/
theorem wallChartCoordinates_mul (w : WallIndex) :
    affineChartFunctionFieldMap (wallAffineChart K w 0) Polynomial.X *
      affineChartFunctionFieldMap (wallAffineChart K w 1) Polynomial.X = 1 := by
  let f (e : Fin 2) := wallAffineChart K w e
  let g := wallLaurentCurveMap K w
  let p := wallLaurentProjectionRingHom K
  let _ : IsDomain (LaurentPolynomial K) := IsLocalization.Away.isDomain (LaurentPolynomial K)
    (show (Polynomial.X : Polynomial K) ≠ 0 from Polynomial.X_ne_zero)
  let _ : IsOpenImmersion g := by
    let _ := wallLaurentLeft_isOpenImmersion K
    change IsOpenImmersion (wallLaurentLeft K ≫ f 0)
    infer_instance
  have h (e : Fin 2) : Spec.map (p e) ≫ f e = g := by
    rw [← wallLaurentProjection_eq_specMap K e, wallLaurentProjection_comp_affineChart]
  let F := (affineChartFunctionFieldMap g).hom
  have hMap (e : Fin 2) : F (p e Polynomial.X) = affineChartFunctionFieldMap (f e) Polynomial.X := by
    let _ : IsOpenImmersion (Spec.map (p e) ≫ f e) := (h e).symm ▸ ‹IsOpenImmersion g›
    let _ : IsOpenImmersion (Spec.map (p e)) := IsOpenImmersion.of_comp (Spec.map (p e)) (f e)
    exact congrArg (fun r : CommRingCat.of (Polynomial K) ⟶ (wallCurve K w).functionField =>
      r Polynomial.X) (affineChartFunctionFieldMap_restrict (f e) (p e) g (h e))
  rw [← hMap 0, ← hMap 1, ← F.map_mul]
  have hLeft : p 0 Polynomial.X = T 1 := Polynomial.toLaurent_X
  have hRight : p 1 Polynomial.X = T (-1) := by
    change invert (Polynomial.toLaurent Polynomial.X) = _
    rw [Polynomial.toLaurent_X, invert_T]
  rw [hLeft, hRight, ← T_add, add_neg_cancel, T_zero, F.map_one]

set_option backward.isDefEq.respectTransparency false in
open Classical in
private theorem wallChartCoordinate_order (w : WallIndex) (e : Fin 2)
    (p : Spec (CommRingCat.of (Polynomial K))) :
    Scheme.ord (affineChartFunctionFieldMap (wallAffineChart K w e) Polynomial.X)
      (wallAffineChart K w e p) = if wallAffineChart K w e p = wallEndpoint K w e then 1 else 0 := by
  let f := wallAffineChart K w e
  have he : f p = wallEndpoint K w e ↔ p = wallChartOrigin K :=
    f.isOpenEmbedding.injective.eq_iff
  change Scheme.ord (affineChartFunctionFieldMap f Polynomial.X) (f p) = _
  rw [he]
  by_cases hp : coheight p = 1
  · exact affineChartFunctionFieldMap_order_eq_indicator f (wallChartOrigin K) p
      Polynomial.X Polynomial.prime_X rfl hp
  · have hn : p ≠ wallChartOrigin K := fun h => hp (h.symm ▸ wallChartOrigin_coheight K)
    rw [if_neg hn]
    apply Scheme.ord_eq_zero_of_coheight_neq_one
    intro h
    exact hp ((coheight_eq_of_isOpenImmersion (x := p) f).symm.trans h)

set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- The principal divisor of the wall coordinate is the left endpoint minus the right endpoint. -/
theorem wallRationalParameter_divisor (w : WallIndex) (x : wallCurve K w) :
    (principalWeilDivisor (Additive.ofMul (wallRationalParameter K w))).val x =
      (if x = wallEndpoint K w 0 then 1 else 0) - (if x = wallEndpoint K w 1 then 1 else 0) := by
  let f (e : Fin 2) := wallAffineChart K w e
  let g : (wallCurve K w).functionField := wallRationalParameter K w
  have hInv : g = (affineChartFunctionFieldMap (f 1) Polynomial.X)⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff (wallChartCoordinate_nonzero K w 1)).mpr (wallChartCoordinates_mul K w)
  have hLeft (p : Spec (CommRingCat.of (Polynomial K))) :
      Scheme.ord g (f 0 p) = if f 0 p = wallEndpoint K w 0 then 1 else 0 :=
    wallChartCoordinate_order K w 0 p
  have hRight (p : Spec (CommRingCat.of (Polynomial K))) :
      Scheme.ord g (f 1 p) = -(if f 1 p = wallEndpoint K w 1 then 1 else 0) := by
    rw [hInv, Scheme.ord_inv, wallChartCoordinate_order]
  have hLeftOrigin : Scheme.ord g (wallEndpoint K w 0) = 1 := by
    simpa [wallEndpoint, f] using hLeft (wallChartOrigin K)
  have hRightOrigin : Scheme.ord g (wallEndpoint K w 1) = -1 := by
    simpa [wallEndpoint, f] using hRight (wallChartOrigin K)
  change Scheme.ord g x = _
  obtain ⟨e, p, rfl⟩ := wallAffineCharts_jointlySurjective K w x
  fin_cases e
  · change Scheme.ord g (f 0 p) =
      (if f 0 p = wallEndpoint K w 0 then 1 else 0) - (if f 0 p = wallEndpoint K w 1 then 1 else 0)
    have hn : f 0 p ≠ wallEndpoint K w 1 := by
      intro h
      have h0 := (hLeft p).symm.trans ((congrArg (Scheme.ord g) h).trans hRightOrigin)
      split at h0 <;> omega
    rw [hLeft, if_neg hn, sub_zero]
  · change Scheme.ord g (f 1 p) =
      (if f 1 p = wallEndpoint K w 0 then 1 else 0) - (if f 1 p = wallEndpoint K w 1 then 1 else 0)
    have hn : f 1 p ≠ wallEndpoint K w 0 := by
      intro h
      have h1 := (hRight p).symm.trans ((congrArg (Scheme.ord g) h).trans hLeftOrigin)
      split at h1 <;> omega
    rw [hRight, if_neg hn, zero_sub]

end Uniruledness.AppendixA
