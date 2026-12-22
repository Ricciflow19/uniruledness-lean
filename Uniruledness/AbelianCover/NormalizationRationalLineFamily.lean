import Uniruledness.AbelianCover.DiagonalCubicBranchChartMap
import Uniruledness.AbelianCover.FermatSecantDominance
import Uniruledness.AbelianCover.GenericDiagonalCubicSplitting
import Uniruledness.AbelianCover.NormalizationGenericFiberDominance
import Uniruledness.AbelianCover.NormalizationRationalLineNonconstant
import Uniruledness.AbelianCover.RationalLineSpreading
import Uniruledness.AbelianCover.RationalPlaneField

/-!
# A dominant algebraic family of rational curves on the normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance rationalFamilyBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance rationalFamilyChartImmersion (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion K i) :=
  maximalChartInclusion_isOpenImmersion K i

variable [CharZero (toricScheme K).functionField]

private abbrev F := RatFunc K
private abbrev L := KummerField (branchScrollGenericCubicRatios K)
private abbrev E := RatFunc (L K)
private abbrev B := BranchAlgebra (hBranchChartSections K 0)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first character chart embeds into a rational function field in a
line parameter over the rational functions of the finite parameter extension. -/
theorem hBranchNormalization_chart_injects_into_rationalLine {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    ∃ g : B K →ₐ[K] RatFunc (RatFunc (L K)), Function.Injective g := by
  let ξ' : L K := algebraMap K (L K) ξ
  have hξ' : IsPrimitiveRoot ξ' 3 := hξ.map_of_injective (algebraMap K (L K)).injective
  let a := branchScrollForward (branchScrollParameterOver K (L K))
  let c := branchScrollDiagonalCoefficients a
  have hC (i : Fin 4) : algebraMap (F K) (L K) (branchScrollGenericDiagonalCoefficients K i) = c i :=
    branchScrollGenericDiagonalCoefficients_map_over K (L K) i
  have hc : c 3 ≠ 0 := by
    rw [← hC]
    exact (map_ne_zero_iff _ (algebraMap (F K) (L K)).injective).mpr
      (branchScrollGenericDiagonalCoefficients_ne_zero K 3)
  have hD : branchScrollMinor a 0 1 2 ≠ 0 := hc
  obtain ⟨r, hr, _, hCube⟩ := branchScrollGenericCubicCoefficientRoots K hξ
  have hRoots (i : Fin 3) : r i.castSucc ^ 3 * c 3 = c i.castSucc := by
    rw [← hC, ← hC]
    exact hCube i.castSucc
  let e := diagonalCubicAffineChartEquiv c hc (fun i : Fin 3 => r i.castSucc)
    (fun i => hr i.castSucc) hRoots
  let f := (fermatSecantAffineChartHom hξ').comp e.symm.toAlgHom
  have hf : Function.Injective f := (fermatSecantAffineChartHom_injective (L K) hξ').comp e.symm.injective
  obtain ⟨j, hj, _⟩ := injective_algHom_liftAway (rationalPlaneFieldMap (L K))
    (rationalPlaneFieldMap_injective (L K)) (fermatAffineSecantPolynomial ξ' 3)
    (fermatAffineSecantPolynomial_fourth_ne_zero hξ')
  obtain ⟨g, hg⟩ := hBranchNormalization_genericFiberChart_algHom K (L K)
  let E := diagonalCubicBranchChartAlgEquiv a hD
  let W := DiagonalCubicBranchOpen a hD
  have hW : Function.Injective ((E.toAlgHom.restrictScalars K).comp g) := E.injective.comp hg
  letI : Nontrivial (B K) :=
    (branchAlgebraCoordinates (hBranchChartSections K 0)).symm.injective.nontrivial
  letI : Nontrivial W := hW.nontrivial
  let x := diagonalCubicRecoveredX a hD
  have hx : x ≠ 0 := by
    intro he
    have h := IsLocalization.Away.algebraMap_isUnit (S := W) x
    rw [he, map_zero] at h
    exact h.ne_zero rfl
  obtain ⟨q, hq, _⟩ := injective_algHom_liftAway (j.comp f) (hj.comp hf) x hx
  exact ⟨(q.restrictScalars K).comp ((E.toAlgHom.restrictScalars K).comp g), hq.comp hW⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A principal open of an affine-line family over a finite type
coefficient algebra maps dominantly to the actual normalization over the
ground field. On the generic line the map cannot factor through the
coefficient field. -/
theorem hBranchNormalization_dominantNonconstantRationalLineFamily {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    let p := toricKummerCoverMap K (hBranchRatio K)
    let m := maximalChartInclusion K 0
    let V := p ⁻¹ᵁ (m ''ᵁ ⊤)
    ∃ (A : Subalgebra K (E K)) (_ : Algebra.FiniteType K A) (d : Polynomial A), d ≠ 0 ∧
      ∃ q : Spec (CommRingCat.of (Localization.Away d)) ⟶ toricKummerCover K (hBranchRatio K),
        IsDominant q ∧ q ≫ p ≫ toricStructureMap K =
          Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away d))) ∧
        ∃ (e : V.toScheme ≅ Spec (CommRingCat.of (B K)))
          (g : B K →ₐ[K] Localization.Away d) (j : Localization.Away d →ₐ[K] RatFunc (E K)),
          q = Spec.map (CommRingCat.ofHom g.toRingHom) ≫ e.inv ≫ V.ι ∧
          (∀ a : Polynomial A, j (algebraMap (Polynomial A) (Localization.Away d) a) =
            algebraMap (Polynomial (E K)) (RatFunc (E K)) (a.map A.val.toRingHom)) ∧
          ¬ ∃ c : B K →ₐ[K] E K,
            (IsScalarTower.toAlgHom K (E K) (RatFunc (E K))).comp c = j.comp g := by
  let R := ChartRing K (chartFacets 0)
  letI : Module.Finite R (B K) := branchAlgebra_moduleFinite _
  letI : Algebra.FiniteType K R := (inferInstance : Algebra.FiniteType K (MvPolynomial (Fin 3) K)).equiv
    (maximalChartRingEquiv K 0).symm
  letI : Algebra.FiniteType K (B K) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K R) (inferInstance : Algebra.FiniteType R (B K))
  obtain ⟨f, hf⟩ := hBranchNormalization_chart_injects_into_rationalLine K hξ
  obtain ⟨A, hA, d, hd, g, k, hg, _, hk, hPoly⟩ := rationalLine_spread_with_polynomialMap f hf
  let X := toricScheme K
  let p := toricKummerCoverMap K (hBranchRatio K)
  let m := maximalChartInclusion K 0
  let U := m ''ᵁ ⊤
  let V := p ⁻¹ᵁ U
  letI : Nonempty U := by
    letI : IsIntegral (faceScheme K (chartFacets 0)) := faceScheme_isIntegral K _
    obtain ⟨x⟩ : Nonempty (faceScheme K (chartFacets 0)) := inferInstance
    exact ⟨⟨m x, ⟨x, trivial, rfl⟩⟩⟩
  letI : Nonempty V := fieldNormalization_preimage_nonempty X (KummerField (hBranchRatio K)) U
  letI : IsDominant V.ι := by
    constructor
    change Dense (Set.range V.ι)
    rw [Scheme.Opens.range_ι]
    obtain ⟨y⟩ : Nonempty V := inferInstance
    exact V.isOpen.dense ⟨y.val, y.property⟩
  let j := Spec.map (CommRingCat.ofHom g.toRingHom)
  letI : IsDominant j := by
    constructor
    change DenseRange (PrimeSpectrum.comap g.toRingHom)
    have hg' : Function.Injective g.toRingHom := hg
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, (RingHom.injective_iff_ker_eq_bot _).mp hg']
    exact bot_le
  obtain ⟨e, he⟩ := hBranchNormalization_has_characterChart K 0 hζ
  let q := j ≫ e.inv ≫ V.ι
  refine ⟨A, hA, d, hd, q, inferInstance, ?_, e, g, k, rfl, hPoly, ?_⟩
  swap
  · rw [hk]
    exact hBranchNormalization_rationalLine_no_constant_genericMap K f hf
  let s := Spec.map (CommRingCat.ofHom (algebraMap R (B K)))
  have hι : V.ι ≫ p = (p ∣_ U) ≫ U.ι := (morphismRestrict_ι p U).symm
  have hE : e.inv ≫ V.ι ≫ p = s ≫ m := by
    rw [hι, ← he, Iso.inv_hom_id_assoc]
  calc
    q ≫ p ≫ toricStructureMap K = j ≫ (e.inv ≫ V.ι ≫ p) ≫ toricStructureMap K := by
      simp only [q, Category.assoc]
    _ = j ≫ s ≫ m ≫ toricStructureMap K := by rw [hE, Category.assoc]
    _ = Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away d))) := by
      rw [maximalChartInclusion_comp_structureMap]
      change j ≫ s ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) = _
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      change g (algebraMap R (B K) (algebraMap K R x)) = _
      rw [← IsScalarTower.algebraMap_apply K R (B K), g.commutes] <;> rfl

/-- Forgetting the generic-line description yields the dominant family
with its ground-field structure map. -/
theorem hBranchNormalization_dominantRationalLineFamily {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ (A : Subalgebra K (E K)) (_ : Algebra.FiniteType K A) (d : Polynomial A), d ≠ 0 ∧
      ∃ q : Spec (CommRingCat.of (Localization.Away d)) ⟶ toricKummerCover K (hBranchRatio K),
        IsDominant q ∧ q ≫ toricKummerCoverMap K (hBranchRatio K) ≫ toricStructureMap K =
          Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away d))) := by
  obtain ⟨A, hA, d, hd, q, hQ, hq, _⟩ :=
    hBranchNormalization_dominantNonconstantRationalLineFamily K hξ hζ
  exact ⟨A, hA, d, hd, q, hQ, hq⟩

end

end Uniruledness.AbelianCover
