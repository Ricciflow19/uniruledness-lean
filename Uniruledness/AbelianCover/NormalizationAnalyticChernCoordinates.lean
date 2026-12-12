import Uniruledness.AbelianCover.CoverCoordinateSplitting
import Uniruledness.AbelianCover.NormalizationCanonicalCoordinatePositivity
import Uniruledness.AbelianCover.RealOneOneChartClasses

/-!
# Toric and exceptional coordinates in the analytic real (1,1) space
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Set Uniruledness.AppendixA
open scoped BigOperators ContDiff

noncomputable section

local instance analyticChernBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance analyticChernBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev V := Fin 3 → ℂ
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev G := ULift CoverCharacter
private abbrev c (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart
private abbrev A (R : NormalizationExceptionalDivisorAtlas) := holomorphicAtlasDerivative (c R)
private abbrev Coh (R : NormalizationExceptionalDivisorAtlas) := AtlasDeRhamTwo (c R) (A R)
private abbrev OneOne (R : NormalizationExceptionalDivisorAtlas) := realOneOneChartClasses (c R) (A R)
private abbrev Coord := (ℝ × ℝ × ℝ) × characterAugmentation ℝ
private abbrev P₀ := liftCoordinates ⟨1, 0, 0⟩

namespace ExceptionalSheetBoundaryAtlas

variable {R : NormalizationExceptionalDivisorAtlas} {a : G} (F : ExceptionalSheetBoundaryAtlas R a)

/-- Restrict to one exceptional sheet and pair with the normalized hyperplane class. -/
def boundaryHyperplanePairing : Coh R →ₗ[ℝ] ℝ :=
  ((4 * Real.pi) ^ 2)⁻¹ •
    (F.surfacePairingLinear toricProjectiveRealBasis (F.boundaryDeRhamTwo P₀)).comp F.restrictDeRhamTwo

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
theorem boundaryHyperplanePairing_toric (x y z : ℝ) :
    F.boundaryHyperplanePairing (R.adaptedToricBackground x y z) = x := by
  let Λ := F.surfacePairingLinear toricProjectiveRealBasis (F.boundaryDeRhamTwo P₀)
  have hP : liftCoordinates ⟨1, 0, 0⟩ = boundaryDivisor 2 := by funext i; fin_cases i <;> rfl
  have hQ : F.boundaryDeRhamTwo (liftCoordinates ⟨0, 1, 0⟩) = 0 := by
    rw [boundaryDeRhamTwo, toricRayZeroDivisorCurvatureClass_basisQ, map_zero]
  have hPP : Λ (F.boundaryDeRhamTwo P₀) = (4 * Real.pi) ^ 2 := F.surfacePairing_boundaryP_squared
  have hNe : (4 * Real.pi) ^ 2 ≠ 0 := by positivity
  change ((4 * Real.pi) ^ 2)⁻¹ * Λ (F.restrictDeRhamTwo
    (x • R.adaptedToricDivisorCurvatureClass (boundaryDivisor 2) +
      y • R.adaptedToricDivisorCurvatureClass (liftCoordinates ⟨0, 1, 0⟩) +
      z • R.adaptedToricDivisorCurvatureClass (boundaryDivisor 5))) = x
  simp only [map_add, map_smul, F.restrictDeRhamTwo_adaptedToricDivisorCurvatureClass_branch,
    F.restrictDeRhamTwo_adaptedToricDivisorCurvatureClass, hQ, ← hP, smul_zero, add_zero,
    hPP, smul_eq_mul]
  field_simp [hNe]

set_option backward.isDefEq.respectTransparency false in
theorem boundaryHyperplanePairing_exceptional
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i)) (b : G) :
    F.boundaryHyperplanePairing (R.curvatureClass b) = if b = a then -2 else 0 := by
  let Λ := F.surfacePairingLinear toricProjectiveRealBasis (F.boundaryDeRhamTwo P₀)
  have hPP : Λ (F.boundaryDeRhamTwo P₀) = (4 * Real.pi) ^ 2 := F.surfacePairing_boundaryP_squared
  have hNe : (4 * Real.pi) ^ 2 ≠ 0 := by positivity
  change ((4 * Real.pi) ^ 2)⁻¹ * Λ (F.restrictDeRhamTwo (R.curvatureClass b)) = _
  split_ifs with h
  · subst b
    rw [F.restrictDeRhamTwo_curvatureClass_self hAdapted, map_zsmul, hPP]
    rw [zsmul_eq_mul]
    field_simp [hNe]
    norm_num
  · rw [F.restrictDeRhamTwo_curvatureClass_of_ne h, map_zero, mul_zero]

end ExceptionalSheetBoundaryAtlas

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas)

/-- The real linear map from toric coefficients to analytic curvature classes. -/
def adaptedToricCoordinateMap : ℝ × ℝ × ℝ →ₗ[ℝ] Coh R where
  toFun v := R.adaptedToricBackground v.1 v.2.1 v.2.2
  map_add' v w := by
    change R.adaptedToricBackground (v.1 + w.1) (v.2.1 + w.2.1) (v.2.2 + w.2.2) = _
    simp only [adaptedToricBackground, add_smul]
    abel
  map_smul' r v := by
    change R.adaptedToricBackground (r * v.1) (r * v.2.1) (r * v.2.2) =
      r • R.adaptedToricBackground v.1 v.2.1 v.2.2
    simp only [adaptedToricBackground, smul_add, mul_smul]

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The toric coefficients are uniquely determined by their real de Rham class. -/
theorem adaptedToricCoordinateMap_injective
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i)) :
    Function.Injective R.adaptedToricCoordinateMap := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  rintro ⟨x, y, z⟩ hv
  have hB : R.adaptedToricBackground x y z = 0 := hv
  let C := normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover normalizationCanonicalCubeCurvatureClass
  let T := R.adaptedMixedCurvaturePairing (rayZeroNormalRealBasis 0 toricProjectiveRealBasis) C
  let δ := 27 * (-4 * Real.pi) ^ 3
  let q (x y z : ℝ) := x ^ 2 + x * y + x * z + y ^ 2 + 2 * y * z
  have hQ (a b d : ℝ) : T (R.adaptedToricBackground a b d) (R.adaptedToricBackground a b d) / δ =
      2 * q a b d :=
    R.adaptedCanonicalCubePairing_toric_coordinates 0 hAdapted a b d
  have hZero : T 0 0 = 0 :=
    (R.adaptedMixedCurvaturePairingLinear (rayZeroNormalRealBasis 0 toricProjectiveRealBasis) C 0).map_zero
  have h0 := hQ x y z
  rw [hB, hZero, zero_div] at h0
  have hShift (a b d : ℝ) : R.adaptedToricBackground (x + a) (y + b) (z + d) =
      R.adaptedToricBackground a b d := by
    have hh := R.adaptedToricCoordinateMap.map_add (x, y, z) (a, b, d)
    change R.adaptedToricBackground (x + a) (y + b) (z + d) =
      R.adaptedToricBackground x y z + R.adaptedToricBackground a b d at hh
    rwa [hB, zero_add] at hh
  have hShiftQ (a b d : ℝ) : 2 * q (x + a) (y + b) (z + d) = 2 * q a b d := by
    rw [← hQ, hShift, hQ]
  have h1 := hShiftQ 1 0 0
  have h2 := hShiftQ 0 1 0
  have h3 := hShiftQ 0 0 1
  dsimp only [q] at h0 h1 h2 h3
  have hx : x = 0 := by nlinarith only [h0, h1, h2, h3]
  have hy : y = 0 := by nlinarith only [h0, h1, h2, h3]
  have hz : z = 0 := by nlinarith only [h0, h1, h2, h3]
  simp [hx, hy, hz]

set_option backward.isDefEq.respectTransparency false in
theorem adaptedToricDivisorCurvatureClass_mem_realOneOne (d : InvariantDivisor) :
    R.adaptedToricDivisorCurvatureClass d ∈ OneOne R := by
  unfold adaptedToricDivisorCurvatureClass
  refine ⟨_, ?_, rfl⟩
  exact chartHermitianLineMetric_curvature_mem_realOneOneChartForms _ _ _ _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem curvatureClass_mem_realOneOne (a : G) : R.curvatureClass a ∈ OneOne R := by
  unfold curvatureClass normalizationAnalyticIdealDivisorCurvatureClass
  refine ⟨_, ?_, rfl⟩
  exact chartHermitianLineMetric_curvature_mem_realOneOneChartForms _ _ _ _ _ _ _ _

private def adaptedCoordinateMap : Coord →ₗ[ℝ] Coh R :=
  R.adaptedToricCoordinateMap.coprod (exceptionalCombination (fun a => R.curvatureClass (ULift.up a)))

set_option backward.isDefEq.respectTransparency false in
/-- The analytic Chern classes define a coordinate map into the real (1,1) subspace. -/
def analyticChernCoordinateMap : Coord →ₗ[ℝ] OneOne R :=
  (R.adaptedCoordinateMap).codRestrict (OneOne R) fun v => by
    change R.adaptedToricBackground v.1.1 v.1.2.1 v.1.2.2 +
      ∑ a : CoverCharacter, v.2.val a • R.curvatureClass (ULift.up a) ∈ OneOne R
    apply (OneOne R).add_mem
    · apply (OneOne R).add_mem ((OneOne R).add_mem
        ((OneOne R).smul_mem _ (R.adaptedToricDivisorCurvatureClass_mem_realOneOne _))
        ((OneOne R).smul_mem _ (R.adaptedToricDivisorCurvatureClass_mem_realOneOne _)))
      exact (OneOne R).smul_mem _ (R.adaptedToricDivisorCurvatureClass_mem_realOneOne _)
    · exact (OneOne R).sum_mem fun a _ => (OneOne R).smul_mem _ (R.curvatureClass_mem_realOneOne _)

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Toric and zero-sum exceptional coordinates give distinct analytic real (1,1) classes. -/
theorem analyticChernCoordinateMap_injective
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i)) : Function.Injective R.analyticChernCoordinateMap := by
  let F (a : CoverCharacter) := Classical.choice (R.exceptionalSheetBoundaryAtlas_nonempty hAdapted (ULift.up a))
  let L (a : CoverCharacter) : Coh R →ₗ[ℝ] ℝ := (F a).boundaryHyperplanePairing
  have hConst (v : ℝ × ℝ × ℝ) (i j : CoverCharacter) :
      L i (R.adaptedToricCoordinateMap v) = L j (R.adaptedToricCoordinateMap v) :=
    ((F i).boundaryHyperplanePairing_toric v.1 v.2.1 v.2.2).trans
      ((F j).boundaryHyperplanePairing_toric v.1 v.2.1 v.2.2).symm
  have hPair (i j : CoverCharacter) :
      L i (R.curvatureClass (ULift.up j)) = if j = i then -2 else 0 := by
    simpa only [ULift.up_inj] using (F i).boundaryHyperplanePairing_exceptional hAdapted (ULift.up j)
  have hInj : Function.Injective R.adaptedCoordinateMap :=
    coverCoordinateMap_injective_of_constant_wall_pairings R.adaptedToricCoordinateMap
      (fun a => R.curvatureClass (ULift.up a)) L (R.adaptedToricCoordinateMap_injective hAdapted) hConst hPair
  intro v w h
  exact hInj (congrArg Subtype.val h)

private theorem analyticChernCoordinate_finrank : Module.finrank ℝ Coord = 29 := by
  simp only [Module.finrank_prod, Module.finrank_self, characterAugmentation_finrank]

/-- As soon as the analytic (1,1) space is finite-dimensional, the geometric
classes give a lower bound of 29 on its real dimension. -/
theorem realOneOneChartClasses_finrank_ge [FiniteDimensional ℝ (OneOne R)]
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i)) :
    29 ≤ Module.finrank ℝ (OneOne R) := by
  rw [← analyticChernCoordinate_finrank]
  exact LinearMap.finrank_le_finrank_of_injective (R.analyticChernCoordinateMap_injective hAdapted)

/-- If the analytic (1,1) space has real dimension 29, the analytic Chern
classes give a basis in the toric and zero-sum exceptional coordinates. -/
def analyticChernCoordinateEquiv
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i))
    (hDim : Module.finrank ℝ (OneOne R) = 29) : Coord ≃ₗ[ℝ] OneOne R := by
  letI : FiniteDimensional ℝ (OneOne R) := FiniteDimensional.of_finrank_pos (hDim.symm ▸ by decide)
  have hInj := R.analyticChernCoordinateMap_injective hAdapted
  exact LinearEquiv.ofBijective R.analyticChernCoordinateMap
    ⟨hInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (analyticChernCoordinate_finrank.trans hDim.symm)).mp hInj⟩

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- With analytic dimension 29, every real (1,1) class has the stated
toric and zero-sum exceptional expression, indexed by the geometric sheets. -/
theorem exists_analyticChernCoordinates
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i))
    (hDim : Module.finrank ℝ (OneOne R) = 29) {α : Coh R} (hα : α ∈ OneOne R) :
    ∃ (x y z : ℝ) (u : G → ℝ), (∑ a, u a = 0) ∧
      α = R.adaptedToricBackground x y z + ∑ a, u a • R.curvatureClass a := by
  let E := R.analyticChernCoordinateEquiv hAdapted hDim
  let v := E.symm ⟨α, hα⟩
  let u (a : G) := v.2.val a.down
  have hSum : (∑ a : CoverCharacter, v.2.val a) = 0 := v.2.property
  refine ⟨v.1.1, v.1.2.1, v.1.2.2, u, ?_, ?_⟩
  · exact (Equiv.sum_comp (Equiv.ulift : G ≃ CoverCharacter) v.2.val).trans hSum
  · have hC := congrArg Subtype.val (E.apply_symm_apply ⟨α, hα⟩)
    change R.adaptedToricBackground v.1.1 v.1.2.1 v.1.2.2 +
      (∑ a : CoverCharacter, v.2.val a • R.curvatureClass (ULift.up a)) = α at hC
    rw [← hC]
    congr 1

end NormalizationExceptionalDivisorAtlas

end

end Uniruledness.AbelianCover
