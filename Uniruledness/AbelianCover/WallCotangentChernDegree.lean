import Uniruledness.AbelianCover.WallCotangentRestrictionRanges
import Uniruledness.AppendixA.WallLineBundleDegree

/-!
# The wall cotangent trace and the degree of a line
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential LaurentPolynomial
open Uniruledness.AppendixA

noncomputable section

variable (K : Type*) [Field K]

local notation "A" => LaurentPolynomial K

private theorem wallLaurentCotangentCoefficient_bijective :
    Function.Bijective (wallLaurentCotangentCoefficient K) := by
  let p := wallLaurentLogCotangentEquiv K
  constructor
  · intro x y h
    apply p.injective
    exact (LaurentPolynomial.isUnit_T (R := K) (-1)).mul_right_cancel h
  · intro a
    refine ⟨p.symm (a * T 1), ?_⟩
    change p (p.symm (a * T 1)) * T (-1) = a
    rw [LinearEquiv.apply_symm_apply, mul_assoc, ← T_add]
    simp

/-- The coefficient of the logarithmic pole of a Laurent differential. -/
def wallLaurentCotangentTrace : Ω[A⁄K] →ₗ[K] K :=
  (wallLaurentPoleCoefficient K).comp (wallLaurentCotangentCoefficient K)

private theorem wallLaurentCotangentTrace_DLog :
    wallLaurentCotangentTrace K (wallLaurentDLog K) = 1 := by
  change (wallLaurentLogCotangentCoordinate K (wallLaurentDLog K) * T (-1)).coeff (-1 : ℤ) = 1
  rw [wallLaurentLogCotangentCoordinate_DLog, one_mul, T_apply, if_pos rfl]

theorem wallLaurentCotangentTrace_dlog (u : Aˣ) :
    wallLaurentCotangentTrace K (unitDLog K u) = (orderAtChartOrigin K (u : A) : K) := by
  rw [laurentUnit_dlog_eq_order]
  change wallLaurentCotangentTrace K
    (orderAtChartOrigin K (u : A) • wallLaurentDLog K) = _
  rw [map_zsmul, wallLaurentCotangentTrace_DLog, zsmul_one]

/-- The coboundaries in the two-chart affine cotangent complex. -/
def wallLaurentCotangentBoundaries : Submodule K Ω[A⁄K] :=
  (cotangentOfAlgHom (Polynomial.toLaurentAlg (R := K))).range ⊔
    (cotangentOfAlgHom (LaurentPolynomial.invert.toAlgHom.comp Polynomial.toLaurentAlg)).range

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
theorem wallLaurentCotangentTrace_ker :
    (wallLaurentCotangentTrace K).ker = wallLaurentCotangentBoundaries K := by
  let c := wallLaurentCotangentCoefficient K
  let L := wallLaurentCotangentLeft K ⊔ wallLaurentCotangentRight K
  let B := wallLaurentCotangentBoundaries K
  have hRange : B.map c = L := by
    unfold B L wallLaurentCotangentBoundaries
    rw [Submodule.map_sup, ← LinearMap.range_comp, ← LinearMap.range_comp]
    exact congrArg₂ (· ⊔ ·) (wallLaurentCotangent_left_range K) (wallLaurentCotangent_right_range K)
  have hMem (x : Ω[A⁄K]) : wallLaurentCotangentTrace K x = 0 ↔ c x ∈ L := by
    change wallLaurentPoleCoefficient K (c x) = 0 ↔
      c x ∈ wallLaurentCotangentLeft K ⊔ wallLaurentCotangentRight K
    rw [← wallLaurentPoleCoefficient_ker K]
    exact LinearMap.mem_ker.symm
  ext x
  rw [LinearMap.mem_ker, hMem, ← hRange]
  constructor
  · rintro ⟨y, hy, he⟩
    obtain rfl := (wallLaurentCotangentCoefficient_bijective K).injective he
    exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Degree-one cohomology of the two-chart cotangent complex is measured
by the Laurent trace. -/
def wallCotangentAffineCechHOneEquiv :
    (Ω[A⁄K] ⧸ wallLaurentCotangentBoundaries K) ≃ₗ[K] K := by
  rw [← wallLaurentCotangentTrace_ker]
  refine (wallLaurentCotangentTrace K).quotKerEquivOfSurjective ?_
  intro a
  refine ⟨a • wallLaurentDLog K, ?_⟩
  simp only [map_smul, wallLaurentCotangentTrace_DLog, smul_eq_mul, mul_one]

/-- The logarithmic differential of the Laurent transition of a wall
line has trace equal to the degree of that line. -/
theorem wallLineBundle_cotangentTrace_degree {w : WallIndex} {M : (wallCurve K w).Modules}
    (E : WallAffineFrames K M) :
    wallLaurentCotangentTrace K (unitDLog K (specStructureModuleIsoUnit
      ((wallFrameOnLaurent K 1 (E 1)).symm ≪≫ wallFrameOnLaurent K 0 (E 0)))) =
      (wallLineBundleDegree K E : K) :=
  wallLaurentCotangentTrace_dlog K _

end

end Uniruledness.AbelianCover
