import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Uniruledness.AbelianCover.ExplicitToricNormalizationCharacterCharts

/-!
# Flatness of the explicit toric normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory TopologicalSpace Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance flatBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance flatMaximalChartImmersion (i : MaximalChart) :
    IsOpenImmersion (maximalChartInclusion K i) := maximalChartInclusion_isOpenImmersion K i

variable [CharZero (toricScheme K).functionField]

private theorem branchAlgebra_spec_flat {A : Type u} [CommRing A] (s : Fin 4 → A) :
    Flat (Spec.map (CommRingCat.ofHom (algebraMap A (BranchAlgebra s)))) := by
  apply Flat.SpecMap_iff.mpr
  exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_linearEquiv (branchAlgebraCoordinates s))

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The finite degree-27 cover is flat: its algebra on every toric affine
chart is free on the 27 characters. -/
theorem hBranchToricKummerCover_flat {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    Flat (toricKummerCoverMap K (hBranchRatio K)) := by
  let X := toricScheme K
  let n := toricKummerCoverMap K (hBranchRatio K)
  let N := toricKummerCover K (hBranchRatio K)
  let U (i : MaximalChart) : X.Opens :=
    maximalChartInclusion K i ''ᵁ (⊤ : (faceScheme K (chartFacets i)).Opens)
  have hU : IsOpenCover U := by
    change iSup U = ⊤
    simp only [U, Scheme.Hom.image_top_eq_opensRange]
    exact (maximalChartCover K).iSup_opensRange
  let C : N.OpenCover := N.openCoverOfIsOpenCover (fun i => n ⁻¹ᵁ U i) (hU.comap n.base.hom)
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Flat.{u}) C).mpr
  intro i
  change Flat ((n ⁻¹ᵁ U i).ι ≫ n)
  obtain ⟨j, hj⟩ := hBranchNormalization_has_characterChart K i hζ
  let p := Spec.map (CommRingCat.ofHom
    (algebraMap (ChartRing K (chartFacets i)) (BranchAlgebra (hBranchChartSections K i))))
  have h : j.hom ≫ p ≫ maximalChartInclusion K i = (n ∣_ U i) ≫ (U i).ι := hj
  rw [← morphismRestrict_ι, ← h]
  letI : Flat p := branchAlgebra_spec_flat (hBranchChartSections K i)
  infer_instance

end Uniruledness.AbelianCover
