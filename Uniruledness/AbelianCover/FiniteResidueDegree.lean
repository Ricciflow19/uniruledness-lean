import Uniruledness.AbelianCover.AffineOpenResidueDegree
import Uniruledness.AbelianCover.FiniteClosedCurveLift

/-!
# Positive degree of the actual finite wall lifts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

set_option maxRecDepth 3072 in
set_option maxHeartbeats 6800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A finite scheme morphism has positive residue degree at every
point of its domain. -/
theorem finiteScheme_residueDegree_pos {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] (x : X) :
    0 < f.residueDegree x := by
  let C := Y.affineCover
  obtain ⟨i, y, hy⟩ := C.exists_eq (f x)
  let U := (C.f i).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange (C.f i)
  have hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  have hx : x ∈ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    exact ⟨y, hy⟩
  obtain ⟨q, hq⟩ := hx
  letI : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  letI : Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) :=
    RingHom.finite_algebraMap.mp (f.finite_app U hU)
  letI : q.asIdeal.IsPrime := q.isPrime
  rw [← hq, affineOpen_residueDegree_eq_inertiaDeg f hU hV q]
  exact Ideal.inertiaDeg_pos q.asIdeal Γ(Y, U)

variable (K : Type u) [Field K] [CharZero K]

local instance finiteWallDegreeIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

/-- The integral curve above each wall has positive degree over that
wall, including at its generic point. -/
theorem hBranchNormalization_has_positiveDegreeWallLift (w : WallIndex) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ (D : Scheme.{u}) (i : D ⟶ Z) (d : D ⟶ wallCurve K w),
      IsIntegral D ∧ IsClosedImmersion i ∧ IsFinite d ∧ Function.Surjective d ∧
      i ≫ p = d ≫ wallCurveInclusion K w ∧ IsProper (d ≫ wallStructureMap K w) ∧
      ∀ x : D, 0 < d.residueDegree x := by
  obtain ⟨D, i, d, hD, hi, hd, hS, hComp, hProp⟩ := hBranchNormalization_has_finiteWallLift K w
  letI : IsFinite d := hd
  exact ⟨D, i, d, hD, hi, hd, hS, hComp, hProp, finiteScheme_residueDegree_pos d⟩

end

end Uniruledness.AbelianCover
