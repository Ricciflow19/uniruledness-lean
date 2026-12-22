import Uniruledness.AbelianCover.ToricAffineLineThroughClosedPoint
import Uniruledness.AbelianCover.AffineLineCurvePointEquivalence
import Uniruledness.AbelianCover.AffineLineClosedCurveCompletion

/-!
# Every actual closed point of the toric scheme has the class of a fixed point
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA Classical

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance toricPointEquivalenceIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance toricPointEquivalenceProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance toricPointEquivalenceNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk
local instance toricPointEquivalenceChart (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion K i) :=
  maximalChartInclusion_isOpenImmersion K i

set_option maxRecDepth 5120 in
set_option maxHeartbeats 23000000 in
set_option backward.isDefEq.respectTransparency false in
/-- An affine line completed in the toric scheme gives an actual
rational equivalence between a closed point and its chart origin. -/
theorem toricChartPoint_sub_fixedPoint_mem_rationalRelations
    (i : MaximalChart) (q : Spec (CommRingCat.of (ChartRing K (chartFacets i))))
    (hq : IsClosed ({q} : Set (Spec (CommRingCat.of (ChartRing K (chartFacets i))))))
    (hx : IsClosed ({maximalChartInclusion K i q} : Set (toricScheme K))) :
    (geometricPointCycle _ (toricFixedPoint K i) (toricFixedPoint_isClosed K i)).val -
      (geometricPointCycle _ (maximalChartInclusion K i q) hx).val ∈ toricZeroRationalRelations K := by
  classical
  let X := toricScheme K
  let j := maximalChartInclusion K i
  let z := j q
  let o := toricFixedPoint K i
  by_cases h : z = o
  · change Function.locallyFinsuppWithin.single o (1 : ℤ) -
      Function.locallyFinsuppWithin.single z 1 ∈ _
    rw [h,sub_self]
    exact (toricZeroRationalRelations K).zero_mem
  obtain ⟨v,hv,hOne⟩ := exists_toricAffineLine_to_closedPoint K i q hq h
  let r := toricAffineLineRingMap K i v
  let k := Spec.map (CommRingCat.ofHom r.toRingHom)
  letI : IsClosedImmersion k := IsClosedImmersion.spec_of_surjective _
    (toricAffineLineRingMap_surjective K i v hv)
  obtain ⟨C,c,l,hInt,hNoeth,hClosed,hOpen,hComp⟩ :=
    exists_affineLine_integralClosedCompletion K j k
  letI := hInt
  letI := hNoeth
  letI := hClosed
  letI := hOpen
  let f := c ≫ toricStructureMap K
  letI : IsProper f := inferInstance
  have hScalar : r.toRingHom.comp (algebraMap K (ChartRing K (chartFacets i))) =
      algebraMap K (Polynomial K) := RingHom.ext r.commutes
  have hLine : l ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) := by
    change l ≫ c ≫ toricStructureMap K = _
    rw [← Category.assoc,hComp,Category.assoc,maximalChartInclusion_comp_structureMap]
    change Spec.map (CommRingCat.ofHom r.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (ChartRing K (chartFacets i)))) = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext_iff.mpr hScalar)
  have hDim := integralFiniteTypeScheme_coheight_le_one_of_affineLine K f l hLine
  have hNG : l (wallChartOrigin K) ≠ genericPoint C := by
    intro he
    have h' := l.isOpenEmbedding.injective
      (he.trans (genericPoint_eq_of_isOpenImmersion l).symm)
    rw [genericPoint_eq_bot_of_affine] at h'
    have hp := congrArg (fun p : Spec (CommRingCat.of (Polynomial K)) => p.asIdeal) h'
    exact Polynomial.X_ne_zero (Ideal.span_singleton_eq_bot.mp hp)
  let D : ToricIntegralClosedCurve K :=
    ⟨C,hInt,hNoeth,c,hClosed,hDim,⟨l (wallChartOrigin K),hNG⟩⟩
  let t := affineChartFunctionFieldMap l Polynomial.X
  let a := t/(t-1)
  have h0 : c (l (wallChartOrigin K)) = o := by
    have he := congrArg (fun f : Spec (CommRingCat.of (Polynomial K)) ⟶ X =>
      f (wallChartOrigin K)) hComp
    exact he.trans (toricAffineLine_zero K i v)
  have h1 : c (l (affineLineOne K)) = z := by
    have he := congrArg (fun f : Spec (CommRingCat.of (Polynomial K)) ⟶ X => f (affineLineOne K)) hComp
    exact he.trans (congrArg j hOne)
  have hCycle : toricCurvePrincipalCycle K D a =
      (geometricPointCycle _ o (toricFixedPoint_isClosed K i)).val -
        (geometricPointCycle _ z hx).val := by
    ext y
    change AlgebraicCycle.map c (fun _ => ()) (fun _ => ()) (rationalFunctionCycle a) y =
      ((Function.locallyFinsuppWithin.single o (1 : ℤ) - Function.locallyFinsuppWithin.single z 1 : AlgebraicCycle X ℤ)) y
    simp only [Function.locallyFinsuppWithin.coe_sub,Pi.sub_apply,Function.locallyFinsuppWithin.single_apply]
    by_cases hy : y ∈ Set.range c
    · obtain ⟨x,rfl⟩ := hy
      rw [closedImmersion_cycle_map_apply_image c (residueDegree_one_closedImmersion c)]
      change Scheme.ord a x = _
      rw [affineLineCurve_principal_zero_one_divisor K f l hLine x,← h0,← h1]
      simp only [c.isClosedEmbedding.injective.eq_iff]
    · rw [closedImmersion_cycle_map_apply_outside c _ y hy]
      have hne₀ : y ≠ o := fun h => hy ⟨l (wallChartOrigin K),h0.trans h.symm⟩
      have hne₁ : y ≠ z := fun h => hy ⟨l (affineLineOne K),h1.trans h.symm⟩
      simp [hne₀,hne₁]
  rw [← hCycle]
  exact AddSubgroup.subset_closure ⟨D,a,rfl⟩

/-- Every closed point has the same class as the chosen toric fixed
point in the full geometric zero-cycle Chow group. -/
theorem toricClosedPointChowClass_eq_fixed (x : toricScheme K) (hx : IsClosed ({x} : Set (toricScheme K))) :
    toricZeroChowClass K (geometricPointCycle _ x hx) =
      toricZeroChowClass K (geometricPointCycle _ (toricFixedPoint K 0) (toricFixedPoint_isClosed K 0)) := by
  obtain ⟨i,q,rfl⟩ := maximalCharts_jointlySurjective K x
  let j := maximalChartInclusion K i
  have hq : IsClosed ({q} : Set (Spec (CommRingCat.of (ChartRing K (chartFacets i))))) := by
    have h := hx.preimage j.continuous
    have he : j ⁻¹' {j q} = {q} := by
      ext a
      exact j.isOpenEmbedding.injective.eq_iff
    rwa [he] at h
  trans toricZeroChowClass K (geometricPointCycle _ (toricFixedPoint K i) (toricFixedPoint_isClosed K i))
  · apply (QuotientAddGroup.mk'_eq_mk' _).mpr
    let a := geometricPointCycle (toricScheme K) (j q) hx
    let b := geometricPointCycle (toricScheme K) (toricFixedPoint K i) (toricFixedPoint_isClosed K i)
    refine ⟨b-a,?_,?_⟩
    · exact toricChartPoint_sub_fixedPoint_mem_rationalRelations K i q hq hx
    · change a+(b-a)=b
      abel
  · exact toricFixedPointChowClass_eq K i 0

end

end Uniruledness.AbelianCover
