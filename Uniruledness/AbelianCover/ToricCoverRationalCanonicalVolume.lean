import Uniruledness.AbelianCover.NormalizationFieldGroundComparison
import Uniruledness.AbelianCover.RationalCotangentDeckBasis
import Uniruledness.AbelianCover.RelativeCanonicalCubeAlgebraMaps
import Uniruledness.AbelianCover.TopExteriorPowerCubeBasis
import Uniruledness.AbelianCover.ToricRationalCanonicalVolume

/-!
# The corrected chart volumes in a single rational cover frame
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential Uniruledness.AppendixA
open scoped BigOperators TensorProduct

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance coverVolumeIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev F := (X K).functionField

local instance coverVolumeBaseGround : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra

variable [CharZero (F K)]

private abbrev L := KummerField (hBranchRatio K)
private abbrev f := toricStructureMap K

local instance coverVolumeGround : Algebra K (L K) := normalizationFieldGroundAlgebra K (X K) (L K) (f K)
local instance coverVolumeGroundSMul : SMul K (L K) := (coverVolumeGround K).toSMul
local instance coverVolumeExtensionSMul : SMul (F K) (L K) := (inferInstance : Algebra (F K) (L K)).toSMul
local instance coverVolumeTower : IsScalarTower K (F K) (L K) :=
  IsScalarTower.of_algebraMap_eq (R := K) (S := F K) (A := L K)
    (fun r => RingHom.congr_fun (normalizationFieldGroundHom_explicitKummer K) r)

private abbrev W := ⋀[L K]^3 Ω[L K⁄K]
private abbrev V := RelativeCanonicalCube K (L K) 3

private def cube (w : W K) : V K := w ⊗ₜ[L K] (w ⊗ₜ[L K] w)

private theorem cube_smul (a : L K) (w : W K) : cube K (a • w) = a ^ 3 • cube K w := by
  simp only [cube, TensorProduct.smul_tmul_smul, pow_succ, pow_zero, one_mul, mul_assoc]

/-- The cubed regular base wedge divided by the squared product of
the four original branch equations in the fixed function field. -/
def toricBranchCorrectedVolume (i : MaximalChart) : V K :=
  let w := exteriorPower.ιMulti (L K) 3 (fun j =>
    KaehlerDifferential.map K K (F K) (L K) (toricRationalRegularBasis K i j))
  let d := (∏ j : Fin 4, algebraMap (F K) (L K) (hBranchFunctionFieldValue K i j)) ^ 2
  d⁻¹ • cube K w

private abbrev g := exteriorPowerSemilinearMap 3 (cotangentOfAlgHomSemilinear (IsScalarTower.toAlgHom K (F K) (L K)))

/-- The common torus volume cube, normalized by the chart-zero
canonical monomial and pulled to the cover function field. -/
def toricCoverCommonCanonicalCubeVolume : V K :=
  algebraMap (F K) (L K) (toricCanonicalChartFunction K 0 ^ 3) •
    cube K (g K (toricRationalLogarithmicVolume K))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 11500000 in
set_option synthInstance.maxHeartbeats 350000 in
set_option backward.isDefEq.respectTransparency false in
/-- The common canonical cube is nonzero in the cover's rational
cotangent line for a separable extension. -/
theorem toricCoverCommonCanonicalCubeVolume_ne_zero [Algebra.IsSeparable (F K) (L K)] :
    toricCoverCommonCanonicalCubeVolume K ≠ 0 := by
  let b := toricRationalRegularBasis K 0
  let c := rationalCotangentBasis (L := L K) b
  let w := exteriorPower.ιMulti (F K) 3 b
  let e := topExteriorPowerEquiv b
  obtain ⟨a, ha⟩ := e.surjective (toricRationalLogarithmicVolume K)
  have ha₀ : a ≠ 0 := by
    intro h
    exact toricRationalLogarithmicVolume_ne_zero K (by simpa only [h, map_zero] using ha.symm)
  have hη : toricRationalLogarithmicVolume K = a • w := by
    have he₁ : e 1 = w := topExteriorPowerEquiv_apply_one b
    rw [← ha, ← he₁, ← map_smul, smul_eq_mul, mul_one]
  have hw : g K w = exteriorPower.ιMulti (L K) 3 c := by
    change exteriorPowerSemilinearMap 3
      (cotangentOfAlgHomSemilinear (IsScalarTower.toAlgHom K (F K) (L K))) w = _
    rw [exteriorPowerSemilinearMap_wedge]
    apply congrArg (exteriorPower.ιMulti (L K) 3)
    funext j
    exact (cotangentOfAlgebraMap_apply (b j)).trans (rationalCotangentBasis_apply b j).symm
  have hC : cube K (g K w) ≠ 0 := by
    rw [hw, show cube K (exteriorPower.ιMulti (L K) 3 c) = topExteriorPowerCubeEquiv c 1 from
      (topExteriorPowerCubeEquiv_apply_one c).symm]
    intro h
    let E := topExteriorPowerCubeEquiv c
    have hZero : E (0 : L K) = (0 : V K) := E.map_zero
    exact one_ne_zero (E.injective (h.trans hZero.symm))
  let q := algebraMap (F K) (L K)
  have hq (x : F K) (hx : x ≠ 0) : q x ≠ 0 := by
    simpa only [map_zero] using q.injective.ne hx
  rw [toricCoverCommonCanonicalCubeVolume, hη, (g K).map_smulₛₗ, cube_smul]
  exact smul_ne_zero (hq _ (pow_ne_zero 3 (toricCanonicalChartFunction_ne_zero K 0)))
    (smul_ne_zero (pow_ne_zero 3 (hq a ha₀)) hC)

/-- The common cover volume multiplied by the Cartier coefficient
of the indicated maximal base chart. -/
def toricCoverCanonicalCubeFrame (i : MaximalChart) : V K :=
  algebraMap (F K) (L K) (canonicalCubeRationalFrame K i) • toricCoverCommonCanonicalCubeVolume K

theorem toricCoverCanonicalCubeFrame_transition (s : FanFace) (i j : MaximalChart)
    (hi : s.val ⊆ chartFacets i) (hj : s.val ⊆ chartFacets j) :
    toricCoverCanonicalCubeFrame K j =
      algebraMap (F K) (L K) (branchLogFaceFieldMap K s (divisorTransition K canonicalCubeBaseDivisor hi hj)) •
        toricCoverCanonicalCubeFrame K i := by
  rw [toricCoverCanonicalCubeFrame, toricCoverCanonicalCubeFrame,
    canonicalCubeRationalFrame_transition K s i j hi hj, map_mul, mul_smul]

theorem toricCoverCanonicalCubeFrame_ne_zero [Algebra.IsSeparable (F K) (L K)] (i : MaximalChart) :
    toricCoverCanonicalCubeFrame K i ≠ 0 := by
  have hd : (∏ j : Fin 4, hBranchFunctionFieldValue K i j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => hBranchFunctionFieldValue_ne_zero K i j)
  have h : canonicalCubeRationalFrame K i ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (toricFunctionFieldCartierFrame K (fun _ => -1) i).ne_zero) (pow_ne_zero _ hd)
  apply smul_ne_zero _ (toricCoverCommonCanonicalCubeVolume_ne_zero K)
  simpa only [map_zero] using (algebraMap (F K) (L K)).injective.ne h

set_option maxHeartbeats 7800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The branch-corrected generators differ from the pullback Cartier
frames of the cubed base divisor by actual units of the maximal charts. -/
theorem toricBranchCorrectedVolume_eq_common (i : MaximalChart) :
    ∃ u : (ChartRing K (chartFacets i))ˣ,
      toricBranchCorrectedVolume K i =
        algebraMap (F K) (L K) (branchLogFaceFieldMap K (maximalFace i) u ^ 3) •
          (algebraMap (F K) (L K) (canonicalCubeRationalFrame K i) • toricCoverCommonCanonicalCubeVolume K) := by
  obtain ⟨u, hu⟩ := toricRationalRegularVolume_eq K i
  let a := branchLogFaceFieldMap K (maximalFace i) u
  let d := ∏ j : Fin 4, hBranchFunctionFieldValue K i j
  let z := toricCanonicalChartFunction K i
  let z₀ := toricCanonicalChartFunction K 0
  let r := canonicalCubeRationalFrame K i
  let η := toricRationalLogarithmicVolume K
  let w := exteriorPower.ιMulti (F K) 3 (toricRationalRegularBasis K i)
  let w' := exteriorPower.ιMulti (L K) 3 (fun j =>
    KaehlerDifferential.map K K (F K) (L K) (toricRationalRegularBasis K i j))
  let q := algebraMap (F K) (L K)
  have hw : g K w = w' := by
    rw [show g K w = exteriorPower.ιMulti (L K) 3
      (cotangentOfAlgHom (IsScalarTower.toAlgHom K (F K) (L K)) ∘ toricRationalRegularBasis K i) from
      exteriorPowerSemilinearMap_wedge 3 _ _]
    exact congrArg (exteriorPower.ιMulti (L K) 3) (funext fun j => cotangentOfAlgebraMap_apply _)
  have hFrame : (d ^ 2)⁻¹ * (a * z) ^ 3 = a ^ 3 * (r * z₀ ^ 3) := by
    have hd : z ^ 3 / d ^ 2 = z₀ ^ 3 * r := toricCanonicalChartFunction_cubed_branch_correction K i
    rw [mul_comm r, ← hd, div_eq_mul_inv]
    ring
  refine ⟨u, ?_⟩
  change ((∏ j : Fin 4, q (hBranchFunctionFieldValue K i j)) ^ 2)⁻¹ • cube K w' =
    q (a ^ 3) • (q r • (q (z₀ ^ 3) • cube K (g K η)))
  rw [← map_prod, ← map_pow, ← map_inv₀, ← hw, show w = (a * z) • η from hu,
    (g K).map_smulₛₗ, cube_smul, ← map_pow, ← mul_smul]
  change (q ((d ^ 2)⁻¹) * q ((a * z) ^ 3)) • cube K (g K η) = _
  rw [← q.map_mul, hFrame, q.map_mul, q.map_mul, mul_smul, mul_smul]

end

end Uniruledness.AbelianCover
