import Uniruledness.AbelianCover.ExplicitTransverseCanonicalCubeFrame

/-!
# Affine cover of the normalization by prescribed rational frames
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance canonicalCubeChartCoverIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance canonicalCubeChartCoverImmersion (i : MaximalChart) :
    IsOpenImmersion (maximalChartInclusion K i) := maximalChartInclusion_isOpenImmersion K i

private abbrev X := toricScheme K
private abbrev F := (X K).functionField

variable [CharZero (F K)]

private abbrev L := KummerField (hBranchRatio K)
private abbrev f := toricStructureMap K
private abbrev A (U : (X K).Opens) := (normalizationSectionsOverBase K (X K) (L K) (f K)).obj (op U)

local instance canonicalCubeChartCoverGround : Algebra K (L K) :=
  normalizationFieldGroundAlgebra K (X K) (L K) (f K)

/-- An affine base open equipped with the chosen frame of the
canonical cube of its inverse image. -/
structure ExplicitCanonicalCubeChart where
  index : MaximalChart
  baseOpen : (X K).Opens
  affine : IsAffineOpen baseOpen
  nonempty : Nonempty baseOpen
  liesInChart : baseOpen ≤ (maximalChartInclusion K index).opensRange
  basis : Module.Basis (Fin 3) (A K baseOpen) Ω[A K baseOpen⁄K]
  generator : RelativeCanonicalCube K (A K baseOpen) 3
  generates : Function.Bijective (fun a : A K baseOpen => a • generator)
  rationalValue : letI := nonempty
    normalizationCanonicalCubeRationalMap K (X K) (L K) (f K) 3 baseOpen generator = toricCoverCanonicalCubeFrame K index

set_option maxRecDepth 2048 in
set_option maxHeartbeats 13500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every point of the base belongs to one of the affine opens
carrying a canonical cube frame with its prescribed rational value. -/
theorem hBranchNormalization_canonicalCubeChart_cover [FiniteDimensional (F K) (L K)]
    [Algebra.IsSeparable (F K) (L K)] (x : X K) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ C : ExplicitCanonicalCubeChart K, x ∈ C.baseOpen := by
  obtain ⟨i, y, hy⟩ := hBranchPolynomialCharts_cover K x
  obtain ⟨C, hx⟩ := hBranchNormalization_transverse_neighbourhood K i y hζ
  letI := C.chartOpenImmersion
  let U := C.chart ''ᵁ ⊤
  letI := C.nonemptyOpen K
  have hU : IsAffineOpen U := by
    change IsAffineOpen (C.chart ''ᵁ ⊤)
    rw [C.chart.image_top_eq_opensRange]
    exact isAffineOpen_opensRange C.chart
  have hSub : U ≤ (maximalChartInclusion K i).opensRange := by
    intro z hz
    obtain ⟨w, _, hw⟩ := hz
    let r := (Spec.map (CommRingCat.ofHom (maximalChartRingEquiv K i).toRingHom))
    have hC : hBranchPolynomialChart K i (Spec.map C.polyRestriction w) = C.chart w :=
      congrArg (fun v : Spec C.ring ⟶ X K => v w) C.polyRestriction_comp
    exact ⟨r (Spec.map C.polyRestriction w), hC.trans hw⟩
  obtain ⟨b⟩ := C.normalizationCotangentBasis K
  obtain ⟨s, hs, hGen⟩ := C.canonicalCubeFrame K
  exact ⟨⟨i, U, hU, inferInstance, hSub, b, s, hGen, hs⟩, hy ▸ hx⟩

end

end Uniruledness.AbelianCover
