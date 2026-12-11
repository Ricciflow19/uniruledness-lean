import Uniruledness.AbelianCover.ExplicitCubicComplexPoint
import Uniruledness.AbelianCover.NormalizationComplexProjection

/-!
# Local cubic solutions inside the global normalization point model
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

local instance cubicPointChartBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance cubicPointChartBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev I := ToricHomogeneousIndex
private abbrev J := Fin 4
private abbrev V := Fin 3 → ℂ
private abbrev K := Spec (CommRingCat.of ℂ)
private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev n := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev p := toricProjectiveEmbedding ℂ
private abbrev F := normalizationComplexProjectiveEmbedding
private abbrev f := pullback.fst (polynomialProjectiveStructureMap I ℂ) (polynomialProjectiveStructureMap J ℂ)
private abbrev g := pullback.snd (polynomialProjectiveStructureMap I ℂ) (polynomialProjectiveStructureMap J ℂ)

variable {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The base and radical coordinates of each local cubic solution give a
point of the actual normalization in its projective product embedding. -/
theorem ExplicitBranchTransverseChart.complexPolynomialSolution_projectivePair_mem
    (a : V → toricComplexPoints)
    (ha : ∀ z, (complexAffinePoint z ≫ hBranchPolynomialChart ℂ i) ≫ p =
      complexProjectiveSchemePoint I (a z).val) (q : C.complexPolynomialSolutions) :
    ((a q.val.1).val, branchComplexProjectiveChart C.perm q.val.2) ∈ normalizationComplexPoints := by
  letI := C.chartOpenImmersion
  letI := C.ground
  let U := C.chart ''ᵁ ⊤
  let W := n ⁻¹ᵁ U
  let B := BranchCubicQuotient (C.branchSections ∘ C.perm)
  let b := Spec.map (CommRingCat.ofHom (algebraMap C.ring B))
  let r := branchCubicToProjective ℂ C.ring C.branchSections C.perm
  obtain ⟨x, hx, hRad⟩ := C.complexPolynomialSolution_has_cubicSpecPoint q
  obtain ⟨e, he, hBranch⟩ := C.has_compatibleGlobalCubicSpecChart ℂ hBranchComplexCubeRoot_primitive
    normalizationComplexBranchMap normalizationComplexBranchMap_over_ground normalizationComplexBranchMap_at_genericPoint
  let y := x ≫ e.inv ≫ W.ι
  have hY : y ≫ n = complexAffinePoint q.val.1 ≫ hBranchPolynomialChart ℂ i := by
    change (x ≫ e.inv ≫ W.ι) ≫ n = _
    simp only [Category.assoc]
    rw [← he, Iso.inv_hom_id_assoc]
    exact hx
  have hYR : y ≫ normalizationComplexBranchMap = x ≫ r := by
    change (x ≫ e.inv ≫ W.ι) ≫ normalizationComplexBranchMap = _
    simp only [Category.assoc]
    rw [← hBranch, Iso.inv_hom_id_assoc]
  refine ⟨y, ?_⟩
  apply pullback.hom_ext
  · change (y ≫ F) ≫ f = (complexProjectiveProductPoint _) ≫ f
    rw [Category.assoc, normalizationComplexProjectiveEmbedding_comp_fst, ← Category.assoc,
      hY, ha, complexProjectiveProductPoint, pullback.lift_fst]
  · change (y ≫ F) ≫ g = (complexProjectiveProductPoint _) ≫ g
    rw [Category.assoc, ← show normalizationComplexBranchMap = F ≫ g from rfl,
      hYR, hRad, complexProjectiveProductPoint, pullback.lift_snd]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every normalized point over the transverse affine base domain
has the corresponding polynomial cubic coordinates. -/
theorem ExplicitBranchTransverseChart.normalizationComplexPoint_has_cubicCoordinates
    (a : V → toricComplexPoints)
    (ha : ∀ z, (complexAffinePoint z ≫ hBranchPolynomialChart ℂ i) ≫ p =
      complexProjectiveSchemePoint I (a z).val)
    (q : normalizationComplexPoints) (z : C.complexBaseDomain) (hz : q.val.1 = (a z.val).val) :
    ∃ t : C.complexPolynomialSolutions, t.val.1 = z.val ∧
      q.val.2 = branchComplexProjectiveChart C.perm t.val.2 := by
  letI := C.chartOpenImmersion
  letI := C.ground
  letI : IsClosedImmersion p := toricProjectiveEmbedding_isClosedImmersion ℂ
  let U := C.chart ''ᵁ ⊤
  let W := n ⁻¹ᵁ U
  let B := BranchCubicQuotient (C.branchSections ∘ C.perm)
  let b := Spec.map (CommRingCat.ofHom (algebraMap C.ring B))
  obtain ⟨h, hZ, _⟩ := (C.complexBaseDomain_iff_existsUnique z.val).mp z.property
  let j := Spec.map (CommRingCat.ofHom h.toRingHom)
  obtain ⟨x, hx⟩ := q.property
  have hGround : x ≫ n = j ≫ C.chart := by
    apply (cancel_mono p).mp
    have hLeft := congrArg (fun k : K ⟶ SegreSource ℂ I J => k ≫ f) hx
    change (x ≫ F) ≫ f = complexProjectiveProductPoint q.val ≫ f at hLeft
    rw [Category.assoc, normalizationComplexProjectiveEmbedding_comp_fst, ← Category.assoc,
      complexProjectiveProductPoint, pullback.lift_fst, hz, ← ha] at hLeft
    have hJ : j ≫ C.chart = complexAffinePoint z.val ≫ hBranchPolynomialChart ℂ i := by
      rw [← C.polyRestriction_comp, ← Category.assoc, C.complexBaseEvaluation_morphism h, hZ]
    rwa [← hJ] at hLeft
  have hRange : range x ⊆ range W.ι := by
    rintro _ ⟨y, rfl⟩
    have hAt : n (x y) = C.chart (j y) := congrArg (fun m : K ⟶ toricScheme ℂ => m y) hGround
    have hIn : x y ∈ W := by
      change n (x y) ∈ C.chart ''ᵁ ⊤
      rw [C.chart.image_top_eq_opensRange, hAt]
      exact ⟨j y, rfl⟩
    exact ⟨⟨x y, hIn⟩, rfl⟩
  let y := IsOpenImmersion.lift W.ι x hRange
  have hy : y ≫ W.ι = x := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨e, he, hBranch⟩ := C.has_compatibleGlobalCubicSpecChart ℂ hBranchComplexCubeRoot_primitive
    normalizationComplexBranchMap normalizationComplexBranchMap_over_ground normalizationComplexBranchMap_at_genericPoint
  have hBase : (y ≫ e.hom) ≫ b = j := by
    apply (cancel_mono C.chart).mp
    rw [Category.assoc, Category.assoc, he, ← Category.assoc y, hy, hGround]
  obtain ⟨t, ht, hT⟩ := C.cubicSpecPoint_has_complexPolynomialSolution h (y ≫ e.hom) hBase
  refine ⟨t, ht.trans hZ, ?_⟩
  have hRight : x ≫ normalizationComplexBranchMap = complexProjectiveSchemePoint J q.val.2 := by
    have h := congrArg (fun k : K ⟶ SegreSource ℂ I J => k ≫ g) hx
    change (x ≫ F) ≫ g = complexProjectiveProductPoint q.val ≫ g at h
    rwa [Category.assoc, ← show normalizationComplexBranchMap = F ≫ g from rfl,
      complexProjectiveProductPoint, pullback.lift_snd] at h
  rw [Category.assoc, hBranch, ← Category.assoc y, hy, hRight] at hT
  apply (complexProjectiveSchemePointsEquiv J).injective
  exact Subtype.ext hT

end

end Uniruledness.AbelianCover
