import Mathlib.RingTheory.Flat.TorsionFree
import Uniruledness.AbelianCover.ExplicitToricNormalizationCharacterCharts
import Uniruledness.AbelianCover.ToricBoundaryAffinePullback

/-!
# The affine equation of the boundary preimage in the normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance normalizationBoundaryBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 4300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalization chart over the specified base chart identifies the
boundary preimage with the affine quotient by the extended ray ideal. -/
theorem hBranchNormalization_boundaryAffineQuotientWithProjection (i : MaximalChart) (a : Fin 6)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    let A := ChartRing K (chartFacets i)
    let B := BranchAlgebra (hBranchChartSections K i)
    let r := rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a
    let I := (Ideal.span ({r} : Set A)).map (algebraMap A B)
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    let b := rayBoundaryInclusion K a
    let f := maximalChartInclusion K i
    letI : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion K i
    ∃ v : Spec (CommRingCat.of B) ⟶ Z, IsOpenImmersion v ∧
      Set.range v = ((p ⁻¹ᵁ f.opensRange : Z.Opens) : Set Z) ∧
      v ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ f ∧
      ∃ e : Spec (CommRingCat.of (B ⧸ I)) ≅ pullback v (pullback.fst p b),
        e.hom ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
  let A := ChartRing K (chartFacets i)
  let B := BranchAlgebra (hBranchChartSections K i)
  let p := toricKummerCoverMap K (hBranchRatio K)
  let b := rayBoundaryInclusion K a
  let f := maximalChartInclusion K i
  letI : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion K i
  let g := CommRingCat.ofHom (algebraMap A B)
  let U := f ''ᵁ (⊤ : (faceScheme K (chartFacets i)).Opens)
  obtain ⟨j, hj⟩ := hBranchNormalization_has_characterChart K i hζ
  let v := j.inv ≫ (p ⁻¹ᵁ U).ι
  letI : IsOpenImmersion v := inferInstanceAs (IsOpenImmersion (j.inv ≫ (p ⁻¹ᵁ U).ι))
  have hv : v ≫ p = Spec.map g ≫ f := by
    calc
      _ = j.inv ≫ (p ∣_ U) ≫ U.ι := by
        change (j.inv ≫ (p ⁻¹ᵁ U).ι) ≫ p = _
        rw [Category.assoc, morphismRestrict_ι]
      _ = _ := by rw [← hj, Iso.inv_hom_id_assoc]
  let I := (Ideal.span ({rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a} : Set A)).map g.hom
  have hLocal : ∃ e : Spec (CommRingCat.of (B ⧸ I)) ≅ pullback (v ≫ p) b,
      e.hom ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
    rw [hv]
    exact toricBoundaryAffinePullback_quotient K i a g
  obtain ⟨e, he⟩ := hLocal
  let q := pullbackRightPullbackFstIso p b v
  have hq : q.inv ≫ pullback.fst v (pullback.fst p b) = pullback.fst (v ≫ p) b :=
    pullbackRightPullbackFstIso_inv_fst p b v
  have hRange : v.opensRange = p ⁻¹ᵁ f.opensRange := by
    change (j.inv ≫ (p ⁻¹ᵁ U).ι).opensRange = _
    rw [Scheme.Hom.opensRange_comp_of_isIso, (p ⁻¹ᵁ U).opensRange_ι]
    exact congrArg (fun V : (toricScheme K).Opens => p ⁻¹ᵁ V) f.image_top_eq_opensRange
  refine ⟨v, inferInstance, ?_, hv, e ≪≫ q.symm, ?_⟩
  · rw [← Scheme.Hom.coe_opensRange v, hRange]
  change (e.hom ≫ q.inv) ≫ pullback.fst _ _ = _
  rw [Category.assoc, hq]
  exact he

/-- The quotient chart covers the preimage of the specified base
maximal affine open. -/
theorem hBranchNormalization_boundaryAffineQuotientOverChart (i : MaximalChart) (a : Fin 6)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    let A := ChartRing K (chartFacets i)
    let B := BranchAlgebra (hBranchChartSections K i)
    let r := rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a
    let I := (Ideal.span ({r} : Set A)).map (algebraMap A B)
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    let b := rayBoundaryInclusion K a
    let f := maximalChartInclusion K i
    letI : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion K i
    ∃ v : Spec (CommRingCat.of B) ⟶ Z, IsOpenImmersion v ∧
      Set.range v = ((p ⁻¹ᵁ f.opensRange : Z.Opens) : Set Z) ∧
      ∃ e : Spec (CommRingCat.of (B ⧸ I)) ≅ pullback v (pullback.fst p b),
        e.hom ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
  obtain ⟨v, hv, hRange, _, e, he⟩ := hBranchNormalization_boundaryAffineQuotientWithProjection K i a hζ
  exact ⟨v, hv, hRange, e, he⟩

/-- The restriction of the boundary preimage to a character chart in
the actual normalization is the affine quotient by the extended ray ideal. -/
theorem hBranchNormalization_boundaryAffineQuotient (i : MaximalChart) (a : Fin 6)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    let A := ChartRing K (chartFacets i)
    let B := BranchAlgebra (hBranchChartSections K i)
    let r := rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a
    let I := (Ideal.span ({r} : Set A)).map (algebraMap A B)
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    let b := rayBoundaryInclusion K a
    ∃ v : Spec (CommRingCat.of B) ⟶ Z, IsOpenImmersion v ∧
      ∃ e : Spec (CommRingCat.of (B ⧸ I)) ≅ pullback v (pullback.fst p b),
        e.hom ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
  obtain ⟨v, hv, _, e, he⟩ := hBranchNormalization_boundaryAffineQuotientOverChart K i a hζ
  exact ⟨v, hv, e, he⟩

set_option backward.isDefEq.respectTransparency false in
/-- The ray equation remains a nonzerodivisor in the character algebra,
because the latter is free over the toric affine coordinate ring. -/
theorem hBranchChart_rayEquation_mul_injective (i : MaximalChart) (a : Fin 6) :
    let A := ChartRing K (chartFacets i)
    let B := BranchAlgebra (hBranchChartSections K i)
    let r := rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a
    Function.Injective (fun x : B => x * algebraMap A B r) := by
  let A := ChartRing K (chartFacets i)
  let B := BranchAlgebra (hBranchChartSections K i)
  let r := rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a
  letI : IsDomain A := chartRing_isDomain K (chartFacets i)
  have hr : r ≠ 0 := AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero
  let c := branchAlgebraCoordinates (hBranchChartSections K i)
  change Function.Injective (fun x : B => x * algebraMap A B r)
  intro x y h
  apply c.injective
  apply smul_right_injective _ hr
  have he (z : B) : r • c z = c (z * algebraMap A B r) := by
    rw [← map_smul, Algebra.smul_def, mul_comm (algebraMap A B r) z]
  exact (he x).trans ((congrArg c h).trans (he y).symm)

end

end Uniruledness.AbelianCover
