import Mathlib.Analysis.Complex.Polynomial.Basic
import Uniruledness.AbelianCover.CoverCanonicalCorrectionWall
import Uniruledness.AbelianCover.ExplicitNormalizationCanonicalCube
import Uniruledness.AbelianCover.NormalizationCanonicalCorrectionSections

/-!
# The canonical cube of the explicit complex threefold
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

local instance complexCanonicalBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ

set_option maxRecDepth 2048 in
set_option maxHeartbeats 15500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The cube of the actual canonical line of the explicit complex
threefold has no nonzero global sections. -/
theorem hBranchComplexKummer_canonicalCube_section_eq_zero :
    letI := hBranchToricFunctionField_charZero ℂ
    let p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
    ∀ x : Γ(schemeCanonicalCube ℂ (p ≫ toricStructureMap ℂ) 3, ⊤), x = 0 := by
  letI := hBranchToricFunctionField_charZero ℂ
  let L := KummerField (hBranchRatio ℂ)
  let p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
  let B := cocycleGluedModule ℂ (divisorUnitCocycle ℂ canonicalCubeBaseDivisor)
  change ∀ x : Γ(schemeCanonicalCube ℂ (p ≫ toricStructureMap ℂ) 3, ⊤), x = 0
  obtain ⟨e⟩ := hBranchNormalization_canonicalCube_pullback ℂ hBranchComplexCubeRoot_primitive
  have h : ∀ s : Γ((Scheme.Modules.pullback p).obj B, ⊤), s = 0 := by
    let P (d : InvariantDivisor) : Prop :=
      ∀ s : Γ((Scheme.Modules.pullback p).obj (cocycleGluedModule ℂ (divisorUnitCocycle ℂ d)), ⊤), s = 0
    have h₁ : P ((1 : ℕ) • canonicalCubeBaseDivisor) :=
      normalizationCanonicalCorrection_section_eq_zero ℂ L 1 (by decide)
    exact (congrArg P (one_nsmul canonicalCubeBaseDivisor)).mp h₁
  intro x
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).injective
  exact (h (e.hom.app ⊤ x)).trans ((e.hom.app ⊤).hom.map_zero).symm

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- On every lift of the exceptional test wall, the actual canonical
cube has degree minus three and hence odd degree. -/
theorem hBranchComplexKummer_canonicalCube_liftedWallDegrees :
    letI := hBranchToricFunctionField_charZero ℂ
    let Z := toricKummerCover ℂ (hBranchRatio ℂ)
    let p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
    let M := schemeCanonicalCube ℂ (p ≫ toricStructureMap ℂ) 3
    ∃ c : CoverCharacter → (wallCurve ℂ 0 ⟶ Z),
      (∀ a, IsClosedImmersion (c a)) ∧ (∀ a, c a ≫ p = wallCurveInclusion ℂ 0) ∧
        ∀ a, ∃ E : WallAffineFrames ℂ ((Scheme.Modules.pullback (c a)).obj M),
          wallLineBundleDegree ℂ E = -3 ∧ (wallLineBundleDegree ℂ E : ZMod 2) = 1 := by
  letI := hBranchToricFunctionField_charZero ℂ
  let ξ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hξ : IsPrimitiveRoot ξ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  obtain ⟨e⟩ := hBranchNormalization_canonicalCube_pullback ℂ hBranchComplexCubeRoot_primitive
  obtain ⟨c, hi, hp, hd⟩ :=
    hBranchNormalization_canonicalCorrection_liftedWallDegrees ℂ hξ hBranchComplexCubeRoot_primitive
  refine ⟨fun a => c (ULift.up a), fun a => hi (ULift.up a), fun a => hp (ULift.up a), fun a => ?_⟩
  let w := c (ULift.up a)
  let j := (Scheme.Modules.pullback w).mapIso e
  obtain ⟨F, hF, hOdd⟩ := hd (ULift.up a)
  let E : WallAffineFrames ℂ _ := fun i => (Scheme.Modules.pullback (wallAffineChart ℂ 0 i)).mapIso j ≪≫ F i
  have h := wallLineBundleDegree_of_iso ℂ j E F
  exact ⟨E, h.trans hF, by rw [h]; exact hOdd⟩

end Uniruledness.AbelianCover
