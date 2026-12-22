import Uniruledness.AbelianCover.CubicCotangentLogFormula
import Uniruledness.AbelianCover.CoordinatePuncturedLaurent
import Uniruledness.AbelianCover.NormalizationAnalyticCotangentBranchWeight
import Uniruledness.AbelianCover.NormalizationInertiaProductCoordinates

/-!
# The cotangent descent formula for actual analytic characters
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite Metric Set TopologicalSpace
open scoped ContDiff

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev H := Fin 2 → ℂ
private abbrev W := H × ℂ
private abbrev c (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose.chart
private abbrev f := normalizationComplexProjectionTopCat

/-- Write an actual analytic cotangent coefficient in the product chart
separating its chosen ramified coordinate. -/
def normalizationAnalyticCotangentProductCoordinates
    (A : NormalizationComplexAnalyticChart) (j : Fin 3) (U : Opens Z)
    (b : holomorphicCotangentSections c U) (p : W) : W →L[ℂ] ℂ :=
  let e := rayZeroNormalProductEquiv j
  (normalizationAnalyticCotangentChartCoordinates A U b (e.symm p)).comp e.symm.toContinuousLinearMap

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15400000 in
set_option backward.isDefEq.respectTransparency false in
/-- In a product neighborhood of an actual mixed cubic chart, an
analytic character has holomorphic descended coefficients in the regular
or logarithmic frame dictated by its branch weight. -/
theorem normalizationAnalyticCotangentCharacter_branchDescent
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) (U : Opens Y)
    (b : holomorphicCotangentSections c (f.frameHom U))
    (hEigen : ∀ g : CoverCharacter,
      (normalizationAnalyticCotangentCharacterDeck (complexCubeRootParameterOfPrimitive hξ) g).app
        (op U) b = cubicDeckWeight ξ a g • b)
    (A : NormalizationComplexAnalyticChart) (B : Finset (Fin 3))
    (hScale : MixedCubicEncodeEquivariant B A.encode) {j : Fin 3} (hj : j ∈ B)
    {S : Set H} (hS : IsOpen S) {R : ℝ} (hR : 0 < R)
    (hProduct : MapsTo (rayZeroNormalProductEquiv j).symm (S ×ˢ closedBall 0 R)
      (holomorphicCotangentExtraChartDomain A.chart (f.frameHom U)))
    (hDeck : ∀ p ∈ S ×ˢ ball 0 R, ∀ t : ZMod 3,
      normalizationComplexBranchMultiplier (A.radicalOrder j.castSucc)
        (complexCubeRootParameterOfPrimitive hξ t).toMul •
          A.chart.symm ((rayZeroNormalProductEquiv j).symm p) ∈ A.chart.source) :
    let m := cubicBranchWeight a (A.radicalOrder j.castSucc)
    let η := normalizationAnalyticCotangentProductCoordinates A j (f.frameHom U) b
    ∃ (T : W → H →L[ℂ] ℂ) (N : W → ℂ),
      DifferentiableOn ℂ T (S ×ˢ ball 0 (R ^ 3)) ∧ DifferentiableOn ℂ N (S ×ˢ ball 0 (R ^ 3)) ∧
      ∀ p ∈ S ×ˢ ball 0 R, ∀ v : W,
        (m = 0 →
          η p v = T (p.1, p.2 ^ 3) v.1 + N (p.1, p.2 ^ 3) * (3 * p.2 ^ 2 * v.2)) ∧
        (m ≠ 0 → p.2 ≠ 0 →
          η p v = p.2 ^ (m : ℕ) *
            (T (p.1, p.2 ^ 3) v.1 + N (p.1, p.2 ^ 3) * (3 * p.2 ^ 2 * v.2 / p.2 ^ 3))) := by
  let e := rayZeroNormalProductEquiv j
  let m := cubicBranchWeight a (A.radicalOrder j.castSucc)
  let D := holomorphicCotangentExtraChartDomain A.chart (f.frameHom U)
  let Ω := normalizationAnalyticCotangentChartCoordinates A (f.frameHom U) b
  let η := normalizationAnalyticCotangentProductCoordinates A j (f.frameHom U) b
  have hD : IsOpen D :=
    A.chart.symm.continuousOn.isOpen_inter_preimage A.chart.open_target (f.frameHom U).isOpen
  have hΩ : DifferentiableOn ℂ Ω D := normalizationAnalyticCotangentChartCoordinates_differentiableOn A _ b
  have hη : DifferentiableOn ℂ η (e.symm ⁻¹' D) :=
    (hΩ.comp e.symm.differentiable.differentiableOn (fun _ h => h)).clm_comp (differentiableOn_const e.symm.toContinuousLinearMap)
  have hSmooth : ContDiffOn ℝ 1 η (S ×ˢ closedBall 0 R) :=
    ((contDiffOn_real_of_complexDifferentiableOn_prod_coordinate
      (hD.preimage e.symm.continuous) hη).of_le (by simp)).mono hProduct
  have hWeight (p : W) (hp : p ∈ S ×ˢ ball 0 R) (k : Fin 3) :
      (η (p.1, ξ ^ (k : ℕ) * p.2)).comp (cubicCoordinateMultiplier (ξ ^ (k : ℕ))) =
        ξ ^ ((k : ℕ) * (m : ℕ)) • η p := by
    let t : ZMod 3 := (k : ℕ)
    have ht : t.val = (k : ℕ) := by simp [t, ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
    have hx : e.symm p ∈ D := hProduct ⟨hp.1, ball_subset_closedBall hp.2⟩
    have h := normalizationAnalyticCotangentCharacter_branchChart_weight hξ a U b hEigen A B hScale hj
      t (e.symm p) hx (hDeck p hp t)
    dsimp only at h
    rw [ht] at h
    let r₀ := ξ ^ (k : ℕ)
    have hRot (q : W) :
        e.symm (cubicCoordinateMultiplier r₀ q) =
          cubicSingleCoordinateRotation j r₀ (e.symm q) := rayZeroNormalProductEquiv_symm_rotation j r₀ q
    apply ContinuousLinearMap.ext
    intro v
    change Ω (e.symm (p.1, r₀ * p.2)) (e.symm (cubicCoordinateMultiplier r₀ v)) =
      ξ ^ ((k : ℕ) * (m : ℕ)) * Ω (e.symm p) (e.symm v)
    have hp' : cubicCoordinateMultiplier r₀ p = (p.1, r₀ * p.2) := by
      apply Prod.ext <;> simp [cubicCoordinateMultiplier, smul_eq_mul]
    rw [← hp', hRot p, hRot v]
    exact congrArg (fun L : V →L[ℂ] ℂ => L (e.symm v)) h
  exact cubicCotangentCharacter_logFormula hξ m hS hR (hη.mono hProduct) hSmooth hWeight

end

end Uniruledness.AbelianCover
