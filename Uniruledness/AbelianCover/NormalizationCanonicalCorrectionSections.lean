import Uniruledness.AbelianCover.NormalizationCartierRegularCoefficients
import Uniruledness.AbelianCover.NormalizationFaceRationalCoefficient
import Uniruledness.AbelianCover.SchemeLineFrameRestrictChart
import Uniruledness.AbelianCover.ToricLineFrameSectionTransitions

/-!
# Vanishing of sections of the pulled-back canonical correction
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance canonicalCorrectionBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance canonicalCorrectionMaximalChartImmersion (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion K i) :=
  maximalChartInclusion_isOpenImmersion K i
local instance canonicalCorrectionFaceImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s
local instance toricCorrectionFaceNonempty (s : FanFace) : Nonempty (toricFaceOpen K s) := by
  letI : IsIntegral (faceScheme K s.val) := faceScheme_isIntegral K s.val
  obtain ⟨a⟩ : Nonempty (faceScheme K s.val) := inferInstance
  exact ⟨⟨toricFaceInclusion K s a, ⟨a, trivial, rfl⟩⟩⟩

private abbrev X := toricScheme K
private abbrev F := (X K).functionField

variable (L : Type u) [Field L] [Algebra (F K) L] [FiniteDimensional (F K) L]

private abbrev Z := fieldNormalization (X K) L
private abbrev p := fieldNormalizationMap (X K) L
private abbrev U (i : MaximalChart) := toricFaceOpen K (maximalFace i)
private abbrev V (i : MaximalChart) := p K L ⁻¹ᵁ U K i

private theorem maximalChartOpen_eq_range (i : MaximalChart) :
    U K i = (maximalChartInclusion K i).opensRange :=
  (maximalChartInclusion K i).image_top_eq_opensRange

set_option maxRecDepth 2048 in
set_option maxHeartbeats 19500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every section of the actual pullback of a positive multiple of
the cubed canonical Cartier correction is zero. -/
theorem normalizationCanonicalCorrection_section_eq_zero [CharZero (F K)] (n : ℕ) (hn : 0 < n)
    (x : Γ((Scheme.Modules.pullback (p K L)).obj
      (cocycleGluedModule K (divisorUnitCocycle K (n • canonicalCubeBaseDivisor))), ⊤)) : x = 0 := by
  let d := n • canonicalCubeBaseDivisor
  let c := divisorUnitCocycle K d
  let B := cocycleGluedModule K c
  let M := (Scheme.Modules.pullback (p K L)).obj B
  let D := cocycleGluedModuleChartFrames K c
  let hMax (i : MaximalChart) := le_of_eq (maximalChartOpen_eq_range K i)
  let E (i : MaximalChart) : SchemeLineFrame M (V K L i) :=
    schemeLineFramePullback (p K L) B (U K i) (schemeLineTrivializationOfSubopen B (maximalChartInclusion K i)
      (D i) (U K i) (hMax i))
  have hFrame (i : MaximalChart) : (E i).sectionValue =
      moduleSectionRestriction M ((p K L).preimage_mono (hMax i))
        (schemeModuleSectionPullback (p K L) B (toricCocycleLineFrame K c i).sectionValue) :=
    schemeLineTrivializationOfSubopen_pullback_sectionValue B (maximalChartInclusion K i) (p K L)
      (D i) (U K i) (hMax i)
  have hLocal (i : MaximalChart) : ∃ a : Γ(Z K L, V K L i),
      a • (E i).sectionValue = moduleSectionRestriction M le_top x := by
    let T := V K L i
    obtain ⟨a, ha⟩ := ((E i).isGenerator T le_rfl).surjective (moduleSectionRestriction M le_top x)
    have hId : moduleSectionRestriction M (le_rfl : T ≤ T) (E i).sectionValue = (E i).sectionValue := by
      unfold moduleSectionRestriction
      rw [show (homOfLE (le_rfl : T ≤ T)).op = 𝟙 (op T) from Subsingleton.elim _ _]
      exact ConcreteCategory.congr_hom (M.presheaf.map_id (op T)) _
    exact ⟨a, by simpa only [hId] using ha⟩
  choose a ha using hLocal
  let q := algebraMap (F K) L
  let v (i : MaximalChart) : F K := toricFunctionFieldCartierFrame K d i
  let value (i : MaximalChart) : L := normalizationToricFaceValue K L (maximalFace i) (a i)
  let z := value 0 * q (v 0)
  have hValue (i : MaximalChart) : value i = z / q (v i) := by
    let s := overlapFace 0 i
    let W := toricFaceOpen K s
    let T := p K L ⁻¹ᵁ W
    let u := divisorTransition K d (Finset.inter_subset_left : s.val ⊆ chartFacets 0)
      (Finset.inter_subset_right : s.val ⊆ chartFacets i)
    let b := normalizationFaceCoefficient K L s W le_rfl u
    have hO : (toricFaceInclusion K s).opensRange =
        (maximalChartInclusion K 0).opensRange ⊓ (maximalChartInclusion K i).opensRange :=
      toricFaceInclusion_opensRange_intersection K (maximalFace 0) (maximalFace i)
    have hO₀ : (toricFaceInclusion K s).opensRange ≤ (maximalChartInclusion K 0).opensRange :=
      hO.le.trans inf_le_left
    have hOᵢ : (toricFaceInclusion K s).opensRange ≤ (maximalChartInclusion K i).opensRange :=
      hO.le.trans inf_le_right
    have hW : W = (toricFaceInclusion K s).opensRange := (toricFaceInclusion K s).image_top_eq_opensRange
    let h₀ : W ≤ U K 0 := (hW.le.trans hO₀).trans (maximalChartOpen_eq_range K 0).ge
    let hᵢ : W ≤ U K i := (hW.le.trans hOᵢ).trans (maximalChartOpen_eq_range K i).ge
    let k₀ := (p K L).preimage_mono h₀
    let kᵢ := (p K L).preimage_mono hᵢ
    have ht : moduleSectionRestriction M kᵢ (E i).sectionValue =
        b • moduleSectionRestriction M k₀ (E 0).sectionValue := by
      rw [hFrame, hFrame, moduleSectionRestriction_comp, moduleSectionRestriction_comp]
      exact toricCocycleLineFrame_pullback_transition K (p K L) c 0 i W le_rfl hO₀ hOᵢ
    let r (j : MaximalChart) (h : W ≤ U K j) : Γ(Z K L, T) :=
      (Z K L).presheaf.map (homOfLE ((p K L).preimage_mono h)).op (a j)
    have hx (j : MaximalChart) (h : W ≤ U K j) :
        r j h • moduleSectionRestriction M ((p K L).preimage_mono h) (E j).sectionValue =
          moduleSectionRestriction M le_top x := by
      let k := (p K L).preimage_mono h
      have hh := congrArg (moduleSectionRestriction M k) (ha j)
      have hSmul : moduleSectionRestriction M k (a j • (E j).sectionValue) =
          r j h • moduleSectionRestriction M k (E j).sectionValue :=
        M.val.map_smul (homOfLE k).op (a j) (E j).sectionValue
      rw [hSmul, moduleSectionRestriction_comp] at hh
      exact hh
    have hScalar : r 0 h₀ = r i hᵢ * b := by
      apply ((E 0).isGenerator T k₀).injective
      have h := (hx 0 h₀).trans (hx i hᵢ).symm
      rw [ht, ← mul_smul] at h
      exact h
    let e := normalizationToricFaceValue K L s
    letI := toricCorrectionFaceNonempty K s
    have hRes (j : MaximalChart) (h : W ≤ U K j) : e (r j h) = value j := by
      letI := toricCorrectionFaceNonempty K (maximalFace j)
      exact ConcreteCategory.congr_hom (normalizationSectionsToField_restrict (X K) L (U K j) W h) (a j)
    have hCoeff : e b = q (branchLogFaceFieldMap K s u) :=
      normalizationFaceCoefficient_toField K L s W le_rfl u
    have hEval := congrArg e.hom hScalar
    change e (r 0 h₀) = e.hom (r i hᵢ * b) at hEval
    rw [e.hom.map_mul, hRes 0 h₀, hRes i hᵢ, hCoeff] at hEval
    have hFrameField : v 0 * branchLogFaceFieldMap K s u = v i :=
      congrArg Units.val (toricFunctionFieldCartierFrame_transition K d s 0 i
        Finset.inter_subset_left Finset.inter_subset_right)
    apply (eq_div_iff ((toricFunctionFieldCartierFrame K d i).isUnit.map q).ne_zero).mpr
    change value i * q (v i) = value 0 * q (v 0)
    rw [← hFrameField, q.map_mul, hEval]
    ring
  have hZero := normalizationCanonicalPowers_chartCoefficients_eq_zero K L n hn z a hValue
  let S : TopCat.Sheaf AddCommGrpCat (TopCat.of (Z K L)) := ⟨M.presheaf, M.isSheaf⟩
  have hCover : iSup (V K L) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨i, b, hb⟩ := maximalCharts_jointlySurjective K (p K L y)
    apply Opens.mem_iSup.mpr
    exact ⟨i, ⟨b, trivial, hb⟩⟩
  apply S.eq_of_locally_eq' (V K L) ⊤ (fun _ => homOfLE le_top) hCover.ge
  intro i
  change moduleSectionRestriction M (le_top : V K L i ≤ ⊤) x =
    moduleSectionRestriction M (le_top : V K L i ≤ ⊤) 0
  rw [← ha i, hZero, Pi.zero_apply, zero_smul]
  exact ((M.presheaf.map (homOfLE (le_top : V K L i ≤ ⊤)).op).hom.map_zero).symm

end

end Uniruledness.AbelianCover
