import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Uniruledness.AbelianCover.NormalizationCotangentDerivedHOne
import Uniruledness.AbelianCover.NormalizationAnalyticChernCoordinates

/-!
# The dimension bound from a complex algebraic comparison map
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory TensorProduct Uniruledness.AppendixA
open scoped TensorProduct

noncomputable section

local instance oneOneComplexificationBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance oneOneComplexificationBaseCharZero : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ
local instance oneOneComplexificationHasExt (X : Scheme.{0}) : HasExt.{0} X.Modules := hasExt_of_enoughInjectives X.Modules

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev g := p ≫ toricStructureMap ℂ
private abbrev H := moduleHOne (schemeRelativeCotangentSheaf ℂ g)

local instance oneOneComplexificationCharted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

private abbrev c (i : Z) := chartAt V i
private abbrev A := holomorphicAtlasDerivative c
private abbrev OneOne := realOneOneChartClasses c A

/-- The scalar extension of the real analytic (1,1) space. -/
abbrev normalizationComplexifiedOneOne := ℂ ⊗[ℝ] OneOne

private theorem complexification_mk_injective {W : Type*} [AddCommGroup W] [Module ℝ W] :
    Function.Injective (TensorProduct.mk ℝ ℂ W 1) := by
  let r := TensorProduct.map Complex.reCLM.toLinearMap (LinearMap.id : W →ₗ[ℝ] W)
  let L := (TensorProduct.lid ℝ W).toLinearMap.comp r
  have h (w : W) : L (TensorProduct.mk ℝ ℂ W 1 w) = w := by
    simp [L, r, TensorProduct.mk_apply, TensorProduct.map_tmul, TensorProduct.lid_tmul]
  exact Function.LeftInverse.injective h

set_option maxHeartbeats 3900000 in
set_option synthInstance.maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- An injective complex comparison with algebraic cotangent cohomology
gives finite real analytic (1,1) dimension at most 29. -/
theorem normalizationOneOne_finrank_le_of_comparison :
    letI := schemeModuleGroundLinear ℂ g
    ∀ compare : normalizationComplexifiedOneOne →ₗ[ℂ] H,
      Function.Injective compare →
      FiniteDimensional ℝ OneOne ∧ Module.finrank ℝ OneOne ≤ 29 := by
  letI := schemeModuleGroundLinear ℂ g
  intro compare hInj
  have hDim : Module.finrank ℂ H = 29 := complexNormalizationCotangentDerivedHOne_finrank
  let := FiniteDimensional.of_finrank_pos (show 0 < Module.finrank ℂ H by rw [hDim]; decide)
  letI : Module ℝ H := Module.compHom H Complex.ofRealHom
  letI : IsScalarTower ℝ ℂ H := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let := FiniteDimensional.trans ℝ ℂ H
  let e : OneOne →ₗ[ℝ] H :=
    (compare.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ OneOne 1)
  have hE : Function.Injective e := hInj.comp complexification_mk_injective
  have hFinite : FiniteDimensional ℝ OneOne := FiniteDimensional.of_injective e hE
  refine ⟨hFinite, ?_⟩
  have h := LinearMap.finrank_le_finrank_of_injective hInj
  rw [Module.finrank_baseChange, hDim] at h
  exact h


set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A comparison injection suffices: the already independent Chern
classes supply the matching lower bound. -/
theorem normalizationOneOne_finrank_eq_of_comparison :
    letI := schemeModuleGroundLinear ℂ g
    ∀ compare : normalizationComplexifiedOneOne →ₗ[ℂ] H,
      Function.Injective compare → Module.finrank ℝ OneOne = 29 := by
  letI := schemeModuleGroundLinear ℂ g
  intro compare hInj
  obtain ⟨hFinite, hUpper⟩ := normalizationOneOne_finrank_le_of_comparison compare hInj
  obtain ⟨R, hAdapted⟩ := normalizationExceptionalDivisorAtlas_exists_normalRefinement
  let e := normalizationRealOneOneEquiv_refinedAtlas R.analyticChart R.cover
  have hFinR := @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _ e.symm.toLinearMap e.symm.injective hFinite
  have hLower := @NormalizationExceptionalDivisorAtlas.realOneOneChartClasses_finrank_ge R hFinR hAdapted
  rw [← e.finrank_eq] at hLower
  exact le_antisymm hUpper hLower

end

end Uniruledness.AbelianCover
