import Uniruledness.AbelianCover.ExplicitCanonicalCubeChartCover
import Uniruledness.AbelianCover.ExplicitCanonicalCubeOverlapTransition
import Uniruledness.AbelianCover.NormalizationCotangentBasisBasicOpen
import Uniruledness.AbelianCover.SchemeCanonicalCubeAffineFrame
import Uniruledness.AbelianCover.SchemeLineFrameLocalTransitions
import Uniruledness.AbelianCover.SchemeLineFrameRestrictChart
import Uniruledness.AbelianCover.ToricLineFrameSectionTransitions

/-!
# The global relative canonical cube of the explicit normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance normalizationCanonicalBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance normalizationCanonicalMaximalImmersion (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion K i) :=
  maximalChartInclusion_isOpenImmersion K i
local instance normalizationCanonicalFaceImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s

private abbrev X := toricScheme K
private abbrev F := (X K).functionField

variable [CharZero (F K)]

private abbrev L := KummerField (hBranchRatio K)
private abbrev Z := toricKummerCover K (hBranchRatio K)
private abbrev p := toricKummerCoverMap K (hBranchRatio K)
private abbrev f := toricStructureMap K
private abbrev g := p K ≫ f K

set_option maxRecDepth 2048 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual cubed canonical module of the explicit threefold is
the pullback of the toric line of `3 K_S + 8 H`. -/
theorem hBranchNormalization_canonicalCube_pullback [FiniteDimensional (F K) (L K)]
    [Algebra.IsSeparable (F K) (L K)] {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    Nonempty (schemeCanonicalCube K (g K) 3 ≅ (Scheme.Modules.pullback (p K)).obj
      (cocycleGluedModule K (divisorUnitCocycle K canonicalCubeBaseDivisor))) := by
  classical
  choose C hC using fun x => hBranchNormalization_canonicalCubeChart_cover K x hζ
  let U (x : X K) := (C x).baseOpen
  let V (x : X K) := p K ⁻¹ᵁ U x
  let M := schemeCanonicalCube K (g K) 3
  let c := divisorUnitCocycle K canonicalCubeBaseDivisor
  let B := cocycleGluedModule K c
  let N := (Scheme.Modules.pullback (p K)).obj B
  letI : IsFinite (p K) := toricKummerCoverMap_isFinite K (hBranchRatio K)
  have hCover : iSup V = ⊤ := by
    apply top_unique
    intro z _
    exact Opens.mem_iSup.mpr ⟨p K z, hC (p K z)⟩
  have hFrames (x : X K) : ∃ E : SchemeLineFrame M (V x),
      E.sectionValue = schemeCanonicalCubeSection K (g K) 3 (V x) (C x).generator :=
    schemeCanonicalCubeSection_isFrame_of_affine K (g K) (V x) ((C x).affine.preimage (p K))
      (C x).basis (C x).generator (C x).generates
  choose E hE using hFrames
  let D (x : X K) : SchemeLineFrame N (V x) :=
    schemeLineFramePullback (p K) B (U x) (schemeLineTrivializationOfSubopen B
      (maximalChartInclusion K (C x).index) (cocycleGluedModuleChartFrames K c (C x).index)
      (U x) (C x).liesInChart)
  have hD (x : X K) : (D x).sectionValue = moduleSectionRestriction N ((p K).preimage_mono (C x).liesInChart)
      (schemeModuleSectionPullback (p K) B (toricCocycleLineFrame K c (C x).index).sectionValue) :=
    schemeLineTrivializationOfSubopen_pullback_sectionValue B (maximalChartInclusion K (C x).index)
      (p K) (cocycleGluedModuleChartFrames K c (C x).index) (U x) (C x).liesInChart
  refine ⟨schemeLineModuleIsoOfLocallyMatchedFrames V hCover E D ?_⟩
  intro x y z hx hy
  obtain ⟨T, hzT, hTx, hTy, hT, ⟨b⟩⟩ := normalizationCotangentBasis_refine_open K (X K) (L K) (f K)
    (U x) (U y) (C x).affine (C x).basis (p K z) hx hy
  let i := (C x).index
  let j := (C y).index
  let s := overlapFace i j
  let q := toricFaceInclusion K s
  have hO : q.opensRange = (maximalChartInclusion K i).opensRange ⊓ (maximalChartInclusion K j).opensRange :=
    toricFaceInclusion_opensRange_intersection K (maximalFace i) (maximalFace j)
  have hi : q.opensRange ≤ (maximalChartInclusion K i).opensRange := hO.le.trans inf_le_left
  have hj : q.opensRange ≤ (maximalChartInclusion K j).opensRange := hO.le.trans inf_le_right
  have hS : T ≤ q ''ᵁ ⊤ :=
    (le_inf (hTx.trans (C x).liesInChart) (hTy.trans (C y).liesInChart)).trans
      (le_of_eq (q.image_top_eq_opensRange.trans hO).symm)
  let kx := (p K).preimage_mono hTx
  let ky := (p K).preimage_mono hTy
  let a := normalizationFaceCoefficient K (L K) s T hS (c.unit i j)
  refine ⟨p K ⁻¹ᵁ T, hzT, kx, ky, a, ?_, ?_⟩
  · letI : Nonempty (U x) := (C x).nonempty
    letI : Nonempty (U y) := (C y).nonempty
    letI : Nonempty T := ⟨⟨p K z, hzT⟩⟩
    have h := normalizationCanonicalCube_cartierTransition K s i j Finset.inter_subset_left
      Finset.inter_subset_right (U x) (U y) T hTx hTy hS hT b (C x).generator (C y).generator
      (C x).rationalValue (C y).rationalValue
    rw [hE, hE, schemeCanonicalCubeSection_restrict, schemeCanonicalCubeSection_restrict]
    change schemeCanonicalCubeSection K (g K) 3 (p K ⁻¹ᵁ T) _ =
      a • schemeCanonicalCubeSection K (g K) 3 (p K ⁻¹ᵁ T) _
    rw [← LinearMap.map_smul]
    exact congrArg (schemeCanonicalCubeSection K (g K) 3 (p K ⁻¹ᵁ T)) h
  · rw [hD, hD, moduleSectionRestriction_comp, moduleSectionRestriction_comp]
    exact toricCocycleLineFrame_pullback_transition K (p K) c i j T hS hi hj

end

end Uniruledness.AbelianCover
