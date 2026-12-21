import Uniruledness.AbelianCover.ToricRayChartMonomialOrders

/-!
# Rational character functions on a fixed integral toric ray surface
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- A character with weight zero on a ray is invertible in the
coordinate ring of the singleton face. -/
theorem rayFaceMonomial_isUnit (a : Fin 6) (m : characterMonoid ({a} : Finset (Fin 6)))
    (hm : rayPairing a m = 0) : IsUnit (AddMonoidAlgebra.single m (1 : K) : ChartRing K {a}) := by
  let n : characterMonoid ({a} : Finset (Fin 6)) := ⟨-(m : Character),by
    intro b hb
    rw [Finset.mem_singleton.mp hb,map_neg,hm,neg_zero]⟩
  apply IsUnit.of_mul_eq_one (AddMonoidAlgebra.single n (1 : K))
  rw [AddMonoidAlgebra.single_mul_single,one_mul]
  have he : m + n = 0 := by
    apply Subtype.ext
    change (m : Character) + -(m : Character) = 0
    abel
  rw [he]
  rfl

variable (S : ToricIntegralClosedSurface K) (a : Fin 6)
    (J : Ideal (ChartRing K {a}))
    (l₀ : Spec (CommRingCat.of (ChartRing K {a} ⧸ J)) ⟶ S.toScheme)
    [Nonempty (Spec (CommRingCat.of (ChartRing K {a} ⧸ J)))] [IsOpenImmersion l₀]

/-- The genuine rational function on a ray surface associated to a
character on its singleton face. -/
def raySurfaceCharacterFunction (m : characterMonoid ({a} : Finset (Fin 6))) :
    letI := S.integral; S.toScheme.functionField := by
  letI := S.integral
  exact affineChartFunctionFieldMap l₀ (Ideal.Quotient.mk J (AddMonoidAlgebra.single m (1 : K)))

/-- A character of zero ray weight gives a nonzero rational function
on the actual integral ray surface. -/
theorem raySurfaceCharacterFunction_ne_zero (m : characterMonoid ({a} : Finset (Fin 6)))
    (hm : rayPairing a m = 0) : raySurfaceCharacterFunction K S a J l₀ m ≠ 0 := by
  letI := S.integral
  exact ((rayFaceMonomial_isUnit K a m hm).map (Ideal.Quotient.mk J)).map
    (affineChartFunctionFieldMap l₀).hom |>.ne_zero

variable (h₀ : l₀ ≫ S.inclusion = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫
    toricFaceInclusion K (rayFanFace a))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
include h₀ in
/-- On any polynomial ray chart, the same regular character has the
same function-field value after restricting to the singleton face. -/
theorem raySurfaceCharacterFunction_regular_chart
    (j : MaximalChart) (k : Fin 3)
    (ha : chartFacet j k = a)
    (l : Spec (CommRingCat.of (MvPolynomial (Fin 2) K)) ⟶ S.toScheme)
    [IsOpenImmersion l]
    (hl : l ≫ S.inclusion = Spec.map (CommRingCat.ofHom (rayChartPlaneRingMap K j k).toRingHom) ≫
      maximalChartInclusion K j)
    (hRange : Set.range l = S.inclusion ⁻¹' Set.range (maximalChartInclusion K j))
    (m : characterMonoid (chartFacets j))
    (hs : ({a} : Finset (Fin 6)) ⊆ chartFacets j) :
    letI := S.integral
    raySurfaceCharacterFunction K S a J l₀ (restrictCharacter hs m) =
      affineChartFunctionFieldMap l (rayChartPlaneRingMap K j k (AddMonoidAlgebra.single m (1 : K))) := by
  subst a
  letI := S.integral
  letI : Nonempty (Spec (CommRingCat.of (MvPolynomial (Fin 2) K))) :=
    ⟨genericPoint (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))⟩
  obtain ⟨p,hp,hComp,hRing⟩ :=
    toricRaySurfaceFaceChart_restriction K S j k J l₀ h₀ l hl hRange
  letI : IsOpenImmersion (Spec.map p) := hp
  let f := affineChartFunctionFieldMap l₀
  let g := affineChartFunctionFieldMap l
  have hFF := affineChartFunctionFieldMap_restrict l p l₀ hComp
  let z : ChartRing K (chartFacets j) := AddMonoidAlgebra.single m 1
  have he := congrArg (fun f : CommRingCat.of (ChartRing K (chartFacets j)) ⟶
    CommRingCat.of (ChartRing K {chartFacet j k} ⧸ J) => f z) hRing
  change p (rayChartPlaneRingMap K j k z) = Ideal.Quotient.mk J (restrictChartRing K hs z) at he
  have hg := congrArg (fun f : CommRingCat.of (MvPolynomial (Fin 2) K) ⟶
    S.toScheme.functionField => f (rayChartPlaneRingMap K j k z)) hFF
  change f (p (rayChartPlaneRingMap K j k z)) = g (rayChartPlaneRingMap K j k z) at hg
  rw [he,restrictChartRing_single] at hg
  exact hg

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
include h₀ in
/-- An arbitrary Laurent character of zero weight on the ray is the
ratio of two regular monomials of zero weight on that ray in any
polynomial surface chart. -/
theorem raySurfaceCharacterFunction_chart_ratio
    (j : MaximalChart) (k : Fin 3) (ha : chartFacet j k = a)
    (l : Spec (CommRingCat.of (MvPolynomial (Fin 2) K)) ⟶ S.toScheme)
    [IsOpenImmersion l]
    (hl : l ≫ S.inclusion = Spec.map (CommRingCat.ofHom (rayChartPlaneRingMap K j k).toRingHom) ≫
      maximalChartInclusion K j)
    (hRange : Set.range l = S.inclusion ⁻¹' Set.range (maximalChartInclusion K j))
    (m : characterMonoid ({a} : Finset (Fin 6))) (hm : rayPairing a m = 0) :
    letI := S.integral
    ∃ u v : characterMonoid (chartFacets j),
      (u : Character) - (v : Character) = m ∧ rayPairing a u = 0 ∧ rayPairing a v = 0 ∧
      raySurfaceCharacterFunction K S a J l₀ m =
        affineChartFunctionFieldMap l (rayChartPlaneRingMap K j k (AddMonoidAlgebra.single u (1 : K))) /
        affineChartFunctionFieldMap l (rayChartPlaneRingMap K j k (AddMonoidAlgebra.single v (1 : K))) := by
  letI := S.integral
  letI : Nonempty (Spec (CommRingCat.of (MvPolynomial (Fin 2) K))) :=
    ⟨genericPoint (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))⟩
  let hs : ({a} : Finset (Fin 6)) ⊆ chartFacets j :=
    Finset.singleton_subset_iff.mpr (ha ▸ Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
  obtain ⟨n,hn⟩ := exists_add_faceDenominator_mem (Finset.Subset.rfl : chartFacets j ⊆ _) m.property
  let v : characterMonoid (chartFacets j) :=
    ⟨n • faceDenominator j {a},(characterMonoid _).nsmul_mem (faceDenominator_mem Finset.Subset.rfl _) _⟩
  let u : characterMonoid (chartFacets j) := ⟨(m : Character) + v,hn⟩
  have hv : rayPairing a v = 0 := by
    change rayPairing a (n • faceDenominator j {a}) = 0
    rw [map_nsmul,faceDenominator_pairing (hs (by simp)),if_pos (Finset.mem_singleton_self _),nsmul_zero]
  have hu : rayPairing a u = 0 := by
    change rayPairing a ((m : Character) + v) = 0
    rw [map_add,hm,hv,zero_add]
  have hExponent : m + restrictCharacter hs v = restrictCharacter hs u := Subtype.ext rfl
  have hChar (w : characterMonoid (chartFacets j)) :=
    raySurfaceCharacterFunction_regular_chart K S a J l₀ h₀ j k ha l hl hRange w hs
  let r := rayChartPlaneRingMap K j k
  let f := (affineChartFunctionFieldMap l).hom
  let g := (affineChartFunctionFieldMap l₀).hom.comp (Ideal.Quotient.mk J)
  have hV : f (r (AddMonoidAlgebra.single v (1 : K))) ≠ 0 := by
    have hNonzero := rayChartPlaneRingMap_monomial_nonzero K j k v (ha.symm ▸ hv)
    exact fun h => hNonzero (affineChartFunctionFieldMap_injective l (h.trans f.map_zero.symm))
  refine ⟨u,v,by change (m : Character) + v - v = m; abel,hu,hv,?_⟩
  apply (eq_div_iff hV).mpr
  change g (AddMonoidAlgebra.single m 1) * f (r (AddMonoidAlgebra.single v 1)) =
    f (r (AddMonoidAlgebra.single u 1))
  rw [← hChar v,← hChar u]
  change g (AddMonoidAlgebra.single m 1) * g (AddMonoidAlgebra.single (restrictCharacter hs v) 1) =
    g (AddMonoidAlgebra.single (restrictCharacter hs u) 1)
  rw [← g.map_mul,AddMonoidAlgebra.single_mul_single,hExponent,one_mul]

end

end Uniruledness.AbelianCover
