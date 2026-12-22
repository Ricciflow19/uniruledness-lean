import Uniruledness.AbelianCover.BranchScrollDiagonalCubic
import Uniruledness.AbelianCover.ExplicitToricNormalizationCharacterCharts

/-!
# Diagonal cubic coordinates give points of the actual normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance diagonalCubicPointBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance diagonalCubicPointBaseChart (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion K i) :=
  maximalChartInclusion_isOpenImmersion K i

variable [CharZero (toricScheme K).functionField]
variable (F : Type u) [Field F] [Algebra K F] [CharZero F]

private abbrev p := toricKummerCoverMap K (hBranchRatio K)
private abbrev R := ChartRing K (chartFacets 0)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A diagonal cubic point in the open chart gives a point of the
actual normalization, with the base projection given by the recovered chart coordinates. -/
theorem hBranchNormalization_point_of_diagonalCubic
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) (t : F) (w : Fin 4 → F)
    (hD : branchScrollMinor (branchScrollForward t) 0 1 2 ≠ 0)
    (hw : ∑ i, branchScrollDiagonalCoefficients (branchScrollForward t) i * w i ^ 3 = 0)
    (hx : branchScrollRecoverX (branchScrollForward t) (fun i => w i ^ 3) ≠ 0) (h₃ : w 3 ≠ 0) :
    ∃ q : Fin 3 → F, q 1 = t ∧ hBranchChartValue 0 3 q ≠ 0 ∧
      ∃ y : Spec (CommRingCat.of F) ⟶ toricKummerCover K (hBranchRatio K),
        y ≫ p K = Spec.map (CommRingCat.ofHom ((MvPolynomial.aeval q).toRingHom.comp
          (maximalChartRingEquiv K 0).toRingHom)) ≫ maximalChartInclusion K 0 := by
  let S := hBranchChartSections K 0
  let B := BranchAlgebra S
  let n := p K
  let j := maximalChartInclusion K 0
  let U := j ''ᵁ ⊤
  obtain ⟨q, hq, hDen, hCube⟩ := hBranchChartZero_radicals_of_diagonalCubic t w hD hw hx h₃
  let a : R K →+* F := (MvPolynomial.aeval q).toRingHom.comp (maximalChartRingEquiv K 0).toRingHom
  letI : Algebra (R K) F := a.toAlgebra
  have hEval (b : Fin 4) : algebraMap (R K) F (S b) = hBranchChartValue 0 b q := by
    change (MvPolynomial.aeval q).toRingHom (maximalChartRingEquiv K 0 ((hBranchSection K b).onChart 0)) = _
    rw [hBranchSection_map_chartValue]
    change hBranchChartValue 0 b (fun j => MvPolynomial.aeval q (MvPolynomial.X j)) = _
    simp only [MvPolynomial.aeval_X]
  let v (i : Fin 3) := w i.castSucc / w 3
  have hv (i : Fin 3) : v i ^ 3 * algebraMap (R K) F (S 3) = algebraMap (R K) F (S i.castSucc) := by
    rw [hEval, hEval]
    exact hCube i
  let e := evaluateBranchRadicals S v hv
  let g := CommRingCat.ofHom e.toRingHom
  let b := CommRingCat.ofHom (algebraMap (R K) B)
  have hRing : b ≫ g = CommRingCat.ofHom a := CommRingCat.hom_ext (RingHom.ext e.commutes)
  have hSpec : Spec.map g ≫ Spec.map b = Spec.map (CommRingCat.ofHom a) := by
    rw [← Spec.map_comp, hRing]
  obtain ⟨k, hk⟩ := hBranchNormalization_has_characterChart K 0 hζ
  have hComp : k.inv ≫ (n ⁻¹ᵁ U).ι ≫ n = Spec.map b ≫ j := by
    rw [← morphismRestrict_ι, ← hk, Iso.inv_hom_id_assoc]
  refine ⟨q, hq, hDen, Spec.map g ≫ k.inv ≫ (n ⁻¹ᵁ U).ι, ?_⟩
  change (Spec.map g ≫ k.inv ≫ (n ⁻¹ᵁ U).ι) ≫ n = Spec.map (CommRingCat.ofHom a) ≫ j
  simp only [Category.assoc]
  rw [hComp, ← Category.assoc, hSpec]

end

end Uniruledness.AbelianCover
