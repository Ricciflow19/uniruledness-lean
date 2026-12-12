import Uniruledness.AbelianCover.ExplicitNormalizationCanonicalCube
import Uniruledness.AbelianCover.NormalizationCartierLineTransition
import Uniruledness.AbelianCover.SchemeLineChernIsomorphism

/-!
# The actual canonical cube has the indicated Cartier equations
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance canonicalCartierBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance canonicalCartierMaximalImmersion (i : MaximalChart) :
    IsOpenImmersion (maximalChartInclusion K i) := maximalChartInclusion_isOpenImmersion K i
local instance canonicalCartierFaceImmersion (s : FanFace) :
    IsOpenImmersion (toricFaceInclusion K s) := toricFaceInclusion_isOpenImmersion K s

private abbrev X := toricScheme K
private abbrev F := (X K).functionField

variable [CharZero (F K)]

private abbrev L := KummerField (hBranchRatio K)
private abbrev Z := fieldNormalization (X K) (L K)
private abbrev p := fieldNormalizationMap (X K) (L K)
private abbrev g := p K ≫ toricStructureMap K

private abbrev M := schemeCanonicalCube K (g K) 3
private abbrev c := divisorUnitCocycle K canonicalCubeBaseDivisor

private abbrev chart (i : MaximalChart) := maximalChartInclusion K i ''ᵁ ⊤

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The global canonical cube admits frames whose regular transition
functions represent the pulled-back canonical correction equations. -/
theorem hBranchNormalization_canonicalCube_cartierFrames
    [FiniteDimensional (F K) (L K)] [Algebra.IsSeparable (F K) (L K)]
    {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) (U : (X K).Opens) [Nonempty U] (hU : IsAffineOpen U) :
    let D := normalizationCartierPullback (X K) (L K) U hU (toricCocycleCartierEquations K (c K))
    ∃ E : ∀ i : MaximalChart, SchemeLineFrame (M K) (p K ⁻¹ᵁ chart K i),
      ∀ (i j : MaximalChart) (T : (X K).Opens) [Nonempty T] (hT : IsAffineOpen T)
        (hS : T ≤ toricFaceInclusion K (overlapFace i j) ''ᵁ ⊤)
        (hi : T ≤ chart K i) (hj : T ≤ chart K j),
        let V := p K ⁻¹ᵁ T
        letI : Nonempty V := fieldNormalization_preimage_nonempty (X K) (L K) T
        let a : Γ(Z K, V) := normalizationFaceCoefficient K (L K) (overlapFace i j) T hS ((c K).unit i j)
        moduleSectionRestriction (M K) ((p K).preimage_mono hj) (E j).sectionValue =
          a • moduleSectionRestriction (M K) ((p K).preimage_mono hi) (E i).sectionValue ∧
        (Z K).germToFunctionField V a = (D.equation i : (Z K).functionField) /
          (D.equation j : (Z K).functionField) := by
  obtain ⟨e⟩ := hBranchNormalization_canonicalCube_pullback K hζ
  let N := (Scheme.Modules.pullback (p K)).obj (cocycleGluedModule K (c K))
  let F := normalizationToricLineFrameAtChart K (L K) (c K)
  let E (i : MaximalChart) := (F i).mapIso e.symm
  refine ⟨E, ?_⟩
  intro i j T _ hT hS hi hj
  let V := p K ⁻¹ᵁ T
  letI : Nonempty V := fieldNormalization_preimage_nonempty (X K) (L K) T
  let a : Γ(Z K, V) := normalizationFaceCoefficient K (L K) (overlapFace i j) T hS ((c K).unit i j)
  obtain ⟨h, hD⟩ := normalizationCartierPullback_matches_lineFrame K (L K) U hU (c K) i j T hT hS hi hj
  refine ⟨?_, hD⟩
  have hRes {k : MaximalChart} (hk : V ≤ p K ⁻¹ᵁ chart K k) :
      moduleSectionRestriction (M K) hk (E k).sectionValue =
        e.inv.app V (moduleSectionRestriction N hk (F k).sectionValue) := by
    let l : op (p K ⁻¹ᵁ chart K k) ⟶ op V := (homOfLE hk).op
    exact (ConcreteCategory.congr_hom (e.inv.mapPresheaf.naturality l) (F k).sectionValue).symm
  change moduleSectionRestriction (M K) ((p K).preimage_mono hj) (E j).sectionValue =
    a • moduleSectionRestriction (M K) ((p K).preimage_mono hi) (E i).sectionValue
  rw [hRes, hRes, ← Scheme.Modules.Hom.app_smul]
  exact congrArg (e.inv.app V) h

end

end Uniruledness.AbelianCover
