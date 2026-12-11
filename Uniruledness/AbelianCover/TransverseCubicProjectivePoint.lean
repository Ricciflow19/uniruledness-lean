import Uniruledness.AbelianCover.BranchCubicProjectiveProduct
import Uniruledness.AbelianCover.BranchProjectivePointRelabel
import Uniruledness.AbelianCover.TransverseProjectiveGenericSpec

/-!
# Projective compatibility of the transverse normalized charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance transverseProjectiveBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev F := (X K).functionField

variable [CharZero (F K)]

private abbrev L := KummerField (hBranchRatio K)
private abbrev n := toricKummerCoverMap K (hBranchRatio K)

local instance transverseProjectiveGround : Algebra K (L K) :=
  ((algebraMap (F K) (L K)).comp (hBranchGroundFieldMap K)).toAlgebra

/-- The projective point obtained from the homogeneous generic radicals. -/
def hBranchNormalization_genericProjectivePoint {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    Spec (CommRingCat.of (L K)) ⟶ branchProjectiveSpace K :=
  branchProjectivePoint K (hBranchProjectiveGenericCoordinates K hζ)
    (hBranchProjectiveGenericCoordinates_ne_zero K hζ 3)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The cubic chart maps its generic point to the same homogeneous radical
tuple, regardless of the branch section chosen as denominator. -/
theorem ExplicitBranchTransverseChart.genericCubicEvaluation_toProjective
    {i : MaximalChart} (C : ExplicitBranchTransverseChart K i)
    {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    letI := C.ground
    Spec.map (CommRingCat.ofHom (ExplicitBranchTransverseChart.genericCubicEvaluation K C hζ)) ≫
        branchCubicToProjective K C.ring C.branchSections C.perm =
      hBranchNormalization_genericProjectivePoint K hζ := by
  letI := C.ground
  let w := hBranchProjectiveGenericCoordinates K hζ
  let π := C.perm
  let s := C.branchSections
  let q := (Ideal.Quotient.mk (Ideal.span (Set.range (branchCubicRelation (s ∘ π))))).comp
    (MvPolynomial.map (algebraMap K C.ring) : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 3) C.ring)
  let f := ExplicitBranchTransverseChart.genericCubicEvaluation K C hζ
  let v := fun j : Fin 3 => w (π j.castSucc) / w (π 3)
  let g : MvPolynomial (Fin 3) K →ₐ[K] L K := MvPolynomial.aeval v
  have h : f.comp q = g.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change f ((Ideal.Quotient.mk _) (MvPolynomial.map (algebraMap K C.ring) (MvPolynomial.C a))) =
        g (MvPolynomial.C a)
      rw [MvPolynomial.map_C]
      exact (ExplicitBranchTransverseChart.genericCubicEvaluation_ground K C hζ a).trans
        (MvPolynomial.aeval_C v a).symm
    · intro j
      change f ((Ideal.Quotient.mk _) (MvPolynomial.map (algebraMap K C.ring) (MvPolynomial.X j))) =
        g (MvPolynomial.X j)
      rw [MvPolynomial.map_X]
      exact (ExplicitBranchTransverseChart.genericCubicEvaluation_root K C hζ j).trans
        (MvPolynomial.aeval_X v j).symm
  change Spec.map (CommRingCat.ofHom f) ≫
      Spec.map (CommRingCat.ofHom q) ≫ branchProjectiveCoordinateAffineInclusion K π = _
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, h]
  exact (branchProjectivePoint_eq_coordinateAffine K w π
    (hBranchProjectiveGenericCoordinates_ne_zero K hζ 3)
    (hBranchProjectiveGenericCoordinates_ne_zero K hζ (π 3))).symm

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual normalized chart has a closed product immersion whose
projective component sends its generic point to the fixed projective point. -/
theorem ExplicitBranchTransverseChart.has_projectiveProductModel_withGenericPoint
    {i : MaximalChart} (C : ExplicitBranchTransverseChart K i)
    {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    letI := C.chartOpenImmersion
    letI := C.ground
    let U := C.chart ''ᵁ ⊤
    let V := n K ⁻¹ᵁ U
    let k := Spec.map (CommRingCat.ofHom (algebraMap K C.ring))
    let p := branchProjectiveStructureMap K
    ∃ (d : Spec (CommRingCat.of (L K)) ⟶ V.toScheme)
        (j : V.toScheme ⟶ pullback k p),
      IsClosedImmersion j ∧
      d ≫ V.ι = extensionToNormalization (X K) (L K) ∧
      j ≫ pullback.fst k p ≫ C.chart = V.ι ≫ n K ∧
      d ≫ j ≫ pullback.snd k p = hBranchNormalization_genericProjectivePoint K hζ := by
  letI := C.chartOpenImmersion
  letI := C.ground
  let U := C.chart ''ᵁ ⊤
  let V := n K ⁻¹ᵁ U
  let k := Spec.map (CommRingCat.ofHom (algebraMap K C.ring))
  let p := branchProjectiveStructureMap K
  let f := Spec.map (CommRingCat.ofHom (ExplicitBranchTransverseChart.genericCubicEvaluation K C hζ))
  obtain ⟨e, he, hG⟩ := ExplicitBranchTransverseChart.has_genericCubicSpecChart K C hζ
  obtain ⟨j, hJ, hF, hS⟩ := branchCubicQuotient_projectiveProductClosedImmersion
    K C.ring C.branchSections C.perm C.denominator C.denominator_eq
  letI : IsClosedImmersion j := hJ
  refine ⟨f ≫ e.inv, e.hom ≫ j, inferInstance, ?_, ?_, ?_⟩
  · simpa only [Category.assoc] using hG
  · simp only [Category.assoc]
    rw [← Category.assoc j, hF, he]
    exact morphismRestrict_ι (n K) U
  · simp only [Category.assoc, Iso.inv_hom_id_assoc, hS]
    exact ExplicitBranchTransverseChart.genericCubicEvaluation_toProjective K C hζ

end

end Uniruledness.AbelianCover
