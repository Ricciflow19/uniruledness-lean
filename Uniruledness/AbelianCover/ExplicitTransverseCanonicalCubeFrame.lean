import Uniruledness.AbelianCover.ExplicitNormalizationCotangentBasisCover
import Uniruledness.AbelianCover.ExplicitTransverseCanonicalCubeRange
import Uniruledness.AbelianCover.RationalLineFrame

/-!
# Local canonical frames with prescribed rational image
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance normalizedCubeFrameIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev F := (X K).functionField

variable [CharZero (F K)]

private abbrev L := KummerField (hBranchRatio K)
private abbrev f := toricStructureMap K
private abbrev A (U : (X K).Opens) := (normalizationSectionsOverBase K (X K) (L K) (f K)).obj (op U)

local instance normalizedCubeFrameGround : Algebra K (L K) := normalizationFieldGroundAlgebra K (X K) (L K) (f K)

variable [FiniteDimensional (F K) (L K)] [Algebra.IsSeparable (F K) (L K)]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a transverse affine normalization chart there is a generating
section whose rational image is exactly the pulled-back Cartier frame. -/
theorem ExplicitBranchTransverseChart.canonicalCubeFrame {i : MaximalChart}
    (C : ExplicitBranchTransverseChart K i) :
    letI := C.chartOpenImmersion
    let U := C.chart ''ᵁ ⊤
    letI := C.ground
    letI := C.nonemptyOpen K
    ∃ s : RelativeCanonicalCube K (A K U) 3,
      normalizationCanonicalCubeRationalMap K (X K) (L K) (f K) 3 U s = toricCoverCanonicalCubeFrame K i ∧
      Function.Bijective (fun a : A K U => a • s) := by
  letI := C.chartOpenImmersion
  letI := C.ground
  letI := C.nonemptyOpen K
  let U := C.chart ''ᵁ ⊤
  let R := A K U
  let w := toricCoverCanonicalCubeFrame K i
  let q := normalizationSectionFieldAlgHom K (X K) (L K) (f K) U
  let Φ : RelativeCanonicalCube K R 3 →ₛₗ[q.toRingHom] RelativeCanonicalCube K (L K) 3 :=
    normalizationCanonicalCubeRationalMap K (X K) (L K) (f K) 3 U
  have hU : IsAffineOpen U := by
    change IsAffineOpen (C.chart ''ᵁ ⊤)
    rw [C.chart.image_top_eq_opensRange]
    exact isAffineOpen_opensRange C.chart
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin 3) R Ω[R⁄K]) := C.normalizationCotangentBasis K
  have hΦ : Function.Injective Φ := normalizationCanonicalCubeRationalMap_injective K (X K) (L K) (f K) U hU b
  have hq : Function.Injective q := normalizationSectionsToField_injective (X K) (L K) U hU
  obtain ⟨e, he⟩ := C.mixedSectionFieldEquiv K
  have hEval (r : R) : C.mixedFieldAlgHom K (e r) = q r := DFunLike.congr_fun he r
  have hRange : Set.range Φ = Set.range (fun r : R => q.toRingHom r • w) := by
    change Set.range (normalizationCanonicalCubeRationalMap K (X K) (L K) (f K) 3 U) = _
    rw [C.canonicalCubeRange_common]
    change Set.range (fun a : C.mixedRing K => C.mixedFieldAlgHom K a • w) = _
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨e.symm a, ?_⟩
      change q (e.symm a) • w = C.mixedFieldAlgHom K a • w
      exact congrArg (fun t : L K => t • w) ((hEval (e.symm a)).symm.trans
        (congrArg (C.mixedFieldAlgHom K) (e.apply_symm_apply a)))
    · rintro ⟨r, rfl⟩
      refine ⟨e r, ?_⟩
      change C.mixedFieldAlgHom K (e r) • w = q r • w
      exact congrArg (fun t : L K => t • w) (hEval r)
  exact rationalLineFrame_of_range (M := RelativeCanonicalCube K R 3)
    (V := RelativeCanonicalCube K (L K) 3) q.toRingHom hq Φ hΦ w
    (toricCoverCanonicalCubeFrame_ne_zero K i) hRange

end

end Uniruledness.AbelianCover
