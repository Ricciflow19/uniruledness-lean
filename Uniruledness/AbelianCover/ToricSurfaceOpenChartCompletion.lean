import Uniruledness.AbelianCover.IntegralOpenChartCompletion
import Uniruledness.AbelianCover.ToricCurveChowGroup

/-!
# Completing affine integral surfaces in toric charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance surfaceCompletionIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance surfaceCompletionProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance surfaceCompletionNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A genuine affine integral surface closed in an open chart of the
toric scheme admits a proper integral closed completion of dimension two. -/
theorem exists_toricSurfaceOpenChartCompletion {A B : CommRingCat.{u}} [IsDomain B]
    (j : Spec A ⟶ toricScheme K) [IsOpenImmersion j]
    (i : Spec B ⟶ Spec A) [IsClosedImmersion i]
    (hDim : letI : Algebra K B :=
      (Spec.preimage ((i ≫ j) ≫ toricStructureMap K)).hom.toAlgebra
      Algebra.trdeg K B = (2 : Cardinal.{u})) :
    ∃ (S : ToricIntegralClosedSurface K) (l : Spec B ⟶ S.toScheme),
      IsOpenImmersion l ∧ l ≫ S.inclusion = i ≫ j ∧
      Set.range l = S.inclusion ⁻¹' Set.range j := by
  let z := j (i (genericPoint (Spec B)))
  let C := reducedPointClosure (toricScheme K) z
  let c := reducedPointClosureInclusion (toricScheme K) z
  letI : IsIntegral C := reducedPointClosure_isIntegral _ _
  letI : IsNoetherian C := reducedPointClosure_isNoetherian _ _
  obtain ⟨l,hl,he⟩ := exists_integralOpenChartCompletion j i
  letI : IsOpenImmersion l := hl
  letI : Nonempty (Spec B) := ⟨genericPoint (Spec B)⟩
  have hMap : l ≫ (c ≫ toricStructureMap K) = (i ≫ j) ≫ toricStructureMap K := by
    rw [← Category.assoc,he]
  have hDim' : letI : Algebra K C.functionField :=
        (genericPointGroundMap K (c ≫ toricStructureMap K)).toAlgebra
      Algebra.trdeg K C.functionField = (2 : Cardinal.{u}) := by
    have h := affineChart_trdeg_eq_functionField K (c ≫ toricStructureMap K) l
    rw [hMap] at h
    exact h.symm.trans hDim
  let S : ToricIntegralClosedSurface K :=
    ⟨C,inferInstance,inferInstance,c,inferInstance,hDim'⟩
  exact ⟨S,l,hl,he,integralOpenChartCompletion_range j i c l he
    (reducedPointClosure_range _ _)⟩

set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- In a factorial affine chart of an integral Noetherian scheme,
every codimension-one point is locally the sole term of a principal divisor. -/
theorem exists_principalOrder_on_factorialChart
    {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    {A : CommRingCat.{u}} [IsDomain A] [UniqueFactorizationMonoid A]
    (f : Spec A ⟶ X) [IsOpenImmersion f]
    (p : Spec A) (hp : coheight p = 1) :
    ∃ v : X.functionField, ∀ q : Spec A,
      Scheme.ord v (f q) = if q = p then 1 else 0 := by
  classical
  have hpIdeal : p.asIdeal.height = 1 := (idealHeight_eq_coheight A p).trans hp
  letI : p.asIdeal.IsPrime := p.isPrime
  obtain ⟨z,hz,hprime⟩ := p.isPrime.exists_mem_prime_of_ne_bot
    (Ideal.ne_bot_of_height_eq_one hpIdeal)
  have hgen := Ideal.eq_span_singleton_of_height_eq_one hpIdeal hz hprime
  refine ⟨affineChartFunctionFieldMap f z,?_⟩
  intro q
  by_cases hq : coheight q = 1
  · exact affineChartFunctionFieldMap_order_eq_indicator f p q z hprime hgen hq
  · have hq' : coheight (f q) ≠ 1 := fun h =>
      hq ((coheight_eq_of_isOpenImmersion (x := q) f).symm.trans h)
    have hne : q ≠ p := fun he => hq (he.symm ▸ hp)
    rw [if_neg hne]
    exact Scheme.ord_eq_zero_of_coheight_neq_one hq' _

end

end Uniruledness.AbelianCover
