import Uniruledness.AbelianCover.ExplicitNormalizationCechCoordinates
import Uniruledness.AbelianCover.NormalizationFaceSectionsBasePullback
import Uniruledness.AbelianCover.ToricFaceCotangentPullbackGeneric
import Uniruledness.AbelianCover.ExplicitKummerRationalCotangentCharacters

/-!
# Algebraic character frames on the actual Čech intersections
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

noncomputable section

local instance characterFrameIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance characterFrameCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev X := toricScheme ℂ
private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev f := toricStructureMap ℂ
private abbrev n := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev R (J : Finset MaximalChart) := ChartRing ℂ (cechCommonRays J)
private abbrev U (J : Finset MaximalChart) := J.inf (toricCechChartOpen ℂ)
private abbrev B (J : Finset MaximalChart) := (schemeSectionsOver ℂ (n ≫ f)).obj (op (n ⁻¹ᵁ U J))

private theorem raySubset {J : Finset MaximalChart} {i : MaximalChart} (hi : i ∈ J) :
    cechCommonRays J ⊆ chartFacets i :=
  fun _ h => mem_cechCommonRays.mp h i hi

private abbrev E (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :=
  normalizationCechSectionEquiv ℂ J ⟨i, hi⟩ i hi hBranchComplexCubeRoot_primitive

/-- The pullback of a toric coefficient to a Čech intersection of the normalization. -/
def normalizationCechBaseCoefficient (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :
    R J →ₐ[ℂ] B J :=
  let s := cechCommonFace J ⟨i, hi⟩
  let e := (toricFaceSectionAlgEquiv ℂ i s (raySubset hi)).toAlgHom
  let j := (schemeSectionsOver ℂ f).map (eqToHom (congrArg op (cechFaceOpen_eq ℂ J ⟨i, hi⟩)))
  (((schemeSectionsOverPullback ℂ f n).app (op (U J))).hom).comp (j.hom.comp e)

/-- The basis function of an algebraic character in the chosen toric vertex frame. -/
def normalizationCechCharacterFrame (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J)
    (a : CoverCharacter) : B J :=
  (E J i hi).symm (branchBasis (branchCechSections ℂ J i hi) a 1)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationCechBaseCoefficient_equiv (J : Finset MaximalChart) (i : MaximalChart)
    (hi : i ∈ J) (r : R J) :
    E J i hi (normalizationCechBaseCoefficient J i hi r) =
      algebraMap (R J) (BranchAlgebra (branchCechSections ℂ J i hi)) r := by
  let s := cechCommonFace J ⟨i, hi⟩
  let h := cechFaceOpen_eq ℂ J ⟨i, hi⟩
  let x := (toricFaceSectionAlgEquiv ℂ i s (raySubset hi)) r
  let e : op (toricFaceOpen ℂ s) ⟶ op (U J) := eqToHom (congrArg op h)
  let g : op (n ⁻¹ᵁ U J) ⟶ op (n ⁻¹ᵁ toricFaceOpen ℂ s) :=
    (eqToIso (congrArg (fun W => n ⁻¹ᵁ W) h)).op.hom
  have hNatural :
      Z.presheaf.map g (n.app (U J) (X.presheaf.map e x)) = n.app (toricFaceOpen ℂ s) x := by
    have h₁ : X.presheaf.map e ≫ n.app (U J) = n.app (toricFaceOpen ℂ s) ≫
        Z.presheaf.map (homOfLE (n.preimage_mono h.ge)).op := by
      rw [← Scheme.Hom.appLE_eq_app, ← Scheme.Hom.appLE_eq_app,
        show e = (homOfLE h.ge).op from Subsingleton.elim _ _,
        Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
    have h₂ : (homOfLE (n.preimage_mono h.ge)).op ≫ g = 𝟙 _ := Subsingleton.elim _ _
    have h₃ : X.presheaf.map e ≫ n.app (U J) ≫ Z.presheaf.map g =
        n.app (toricFaceOpen ℂ s) := by
      rw [← Category.assoc, h₁, Category.assoc, ← Z.presheaf.map_comp, h₂, Z.presheaf.map_id,
        Category.comp_id]
    exact ConcreteCategory.congr_hom h₃ x
  change normalizationFaceSectionEquiv ℂ i s (raySubset hi) hBranchComplexCubeRoot_primitive
    (Z.presheaf.map g (n.appLE _ _ le_rfl (X.presheaf.map e x))) = _
  rw [Scheme.Hom.appLE_eq_app, hNatural]
  exact normalizationFaceSectionEquiv_pullback ℂ i s (raySubset hi) hBranchComplexCubeRoot_primitive r

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationCechCharacterFrame_restrict {J T : Finset MaximalChart} (h : J ⊆ T)
    (i : MaximalChart) (hi : i ∈ J) (a : CoverCharacter) :
    Z.presheaf.map (homOfLE (n.preimage_mono (cechOpen_le ℂ h))).op
      (normalizationCechCharacterFrame J i hi a) =
      normalizationCechCharacterFrame T i (h hi) a := by
  apply (E T i (h hi)).injective
  rw [normalizationCechSectionEquiv_restrict ℂ J T ⟨i, hi⟩ ⟨i, h hi⟩ h i hi]
  unfold normalizationCechCharacterFrame branchCechRestrict
  rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, branchAlgebraMap_basis, map_one]
  rfl

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationCechCharacterFrame_changeFrame (J : Finset MaximalChart)
    (i j : MaximalChart) (hi : i ∈ J) (hj : j ∈ J) (a : CoverCharacter) :
    normalizationCechCharacterFrame J j hj a =
      normalizationCechBaseCoefficient J i hi
        (cechChangeFrame ℂ (branchCharacterDivisor a) J i j hi hj : R J) *
        normalizationCechCharacterFrame J i hi a := by
  apply (E J i hi).injective
  rw [map_mul, normalizationCechBaseCoefficient_equiv]
  change E J i hi ((E J j hj).symm _) = _ * E J i hi ((E J i hi).symm _)
  rw [normalizationCechSectionEquiv_changeFrame ℂ J ⟨i, hi⟩ i j hi hj,
    RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  let s := branchCechSections ℂ J j hj
  let t := branchCechSections ℂ J i hi
  let u := cechChangeFrame ℂ (boundaryDivisor 5) J i j hi hj
  let v := cechChangeFrame ℂ (branchCharacterDivisor a) J i j hi hj
  have hv : (v : R J) = ((↑u⁻¹ : R J) ^ characterDegree a) := by
    unfold v u cechChangeFrame
    rw [branchCharacterDivisor_transition, Units.val_pow_eq_pow_val]
  rw [hv]
  change branchFrameEquiv s u (branchBasis s a 1) =
    algebraMap (R J) (BranchAlgebra t) ((↑u⁻¹ : R J) ^ characterDegree a) * branchBasis t a 1
  rw [branchFrameEquiv_basis]
  change branchBasis t a (((↑u⁻¹ : R J) ^ characterDegree a) * 1) =
    branchBasis t 0 ((↑u⁻¹ : R J) ^ characterDegree a) * branchBasis t a 1
  simp

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationCechBaseCoefficient_restrict {J T : Finset MaximalChart} (h : J ⊆ T)
    (i j : MaximalChart) (hi : i ∈ J) (hj : j ∈ T) (r : R J) :
    Z.presheaf.map (homOfLE (n.preimage_mono (cechOpen_le ℂ h))).op
        (normalizationCechBaseCoefficient J i hi r) =
      normalizationCechBaseCoefficient T j hj (restrictCechFace ℂ h r) := by
  have sameFrame :
      Z.presheaf.map (homOfLE (n.preimage_mono (cechOpen_le ℂ h))).op
          (normalizationCechBaseCoefficient J i hi r) =
        normalizationCechBaseCoefficient T i (h hi) (restrictCechFace ℂ h r) := by
    apply (E T i (h hi)).injective
    rw [normalizationCechSectionEquiv_restrict ℂ J T ⟨i, hi⟩ ⟨i, h hi⟩ h i hi,
      normalizationCechBaseCoefficient_equiv, normalizationCechBaseCoefficient_equiv]
    exact branchAlgebraMap_algebraMap (restrictCechFace ℂ h).toRingHom (branchCechSections ℂ J i hi) r
  rw [sameFrame]
  apply (E T j hj).injective
  rw [normalizationCechSectionEquiv_changeFrame ℂ T ⟨j, hj⟩ j i hj (h hi),
    normalizationCechBaseCoefficient_equiv, normalizationCechBaseCoefficient_equiv]
  exact (branchFrameEquiv (branchCechSections ℂ T i (h hi))
    (cechChangeFrame ℂ (boundaryDivisor 5) T j i hj (h hi))).commutes _

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationCechCharacterFrame_toField (J : Finset MaximalChart) (i : MaximalChart)
    (hi : i ∈ J) [Nonempty (U J)] (a : CoverCharacter) :
    normalizationSectionsToField X (KummerField (hBranchRatio ℂ)) (U J)
      (normalizationCechCharacterFrame J i hi a) =
        hBranchGenericCharacterFunction ℂ i hBranchComplexCubeRoot_primitive a := by
  let s := cechCommonFace J ⟨i, hi⟩
  let h := cechFaceOpen_eq ℂ J ⟨i, hi⟩
  letI : Nonempty (toricFaceOpen ℂ s) := h.symm ▸ (inferInstance : Nonempty (U J))
  let g : op (n ⁻¹ᵁ U J) ⟶ op (n ⁻¹ᵁ toricFaceOpen ℂ s) :=
    (eqToIso (congrArg (fun W => n ⁻¹ᵁ W) h)).op.hom
  let x := normalizationCechCharacterFrame J i hi a
  have hr : normalizationSectionsToField X (KummerField (hBranchRatio ℂ)) (toricFaceOpen ℂ s)
        (Z.presheaf.map g x) =
      normalizationSectionsToField X (KummerField (hBranchRatio ℂ)) (U J) x := by
    have hh : g = (homOfLE (n.preimage_mono h.le)).op := Subsingleton.elim _ _
    rw [hh]
    exact ConcreteCategory.congr_hom (normalizationSectionsToField_restrict X _ _ _ h.le) x
  rw [← hr]
  have hEq : normalizationFaceSectionEquiv ℂ i s (raySubset hi) hBranchComplexCubeRoot_primitive
      (Z.presheaf.map g x) = branchBasis (branchCechSections ℂ J i hi) a 1 :=
    (E J i hi).apply_symm_apply _
  rw [← normalizationFaceSectionEquiv_toField ℂ i s (raySubset hi) hBranchComplexCubeRoot_primitive,
    hEq]
  let b := branchCechSections ℂ J i hi
  letI : IsOpenImmersion (toricFaceInclusion ℂ s) := toricFaceInclusion_isOpenImmersion ℂ s
  letI : IsIntegral (faceScheme ℂ s.val) := faceScheme_isIntegral ℂ s.val
  let β := (affineChartFunctionFieldMap (toricFaceInclusion ℂ s)).hom
  change hBranchGenericFiberEquiv ℂ i hBranchComplexCubeRoot_primitive
      (branchAlgebraMap β b (branchBasis b a 1)) = _
  rw [branchAlgebraMap_basis, map_one]
  rfl

end

end Uniruledness.AbelianCover
