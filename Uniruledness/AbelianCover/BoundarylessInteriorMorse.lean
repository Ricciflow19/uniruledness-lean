import Uniruledness.AbelianCover.BoundarylessInteriorAtlas
import Uniruledness.AbelianCover.PSCMorseHessian

/-! Height functions on a manifold with boundary retain their
interior Morse data on the boundaryless interior. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {J H W : Type} [Fintype J] [DecidableEq J] [TopologicalSpace H]
  [TopologicalSpace W] [ChartedSpace H W] (I : ModelWithCorners ℝ (J → ℝ) H)
  [IsManifold I ∞ W]

/-- Criticality and regularity of the restricted height are the same
as in the original ambient manifold. -/
theorem boundarylessInterior_height_mfderiv (f : W → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (p : manifoldInteriorOpen I (M := W)) :
    letI := boundarylessInteriorChartedSpace I (M := W)
    (mfderiv 𝓘(ℝ, J → ℝ) 𝓘(ℝ, ℝ) (f ∘ Subtype.val) p : (J → ℝ) →L[ℝ] ℝ) =
      mfderiv I 𝓘(ℝ, ℝ) f p.1 := by
  let := boundarylessInteriorChartedSpace I (M := W)
  let := boundarylessInterior_isManifold I (M := W)
  rw [mfderiv_comp p ((hf p.1).mdifferentiableAt (by simp))
    ((boundarylessInterior_contMDiff_inclusion I p).mdifferentiableAt (by simp)),
    boundarylessInterior_mfderiv_inclusion I]
  let D : (J → ℝ) →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f p.1
  change D.comp (ContinuousLinearMap.id ℝ (J → ℝ)) = D
  exact D.comp_id

/-- Centering the extended chart of the ambient manifold gives the
same height germ as centering the corresponding interior chart. -/
theorem boundarylessInterior_centeredHeight_germ (f : W → ℝ)
    (p : manifoldInteriorOpen I (M := W)) :
    letI := boundarylessInteriorChartedSpace I (M := W)
    centeredMorseCoordinateFunction (I := J) (f ∘ Subtype.val) p =ᶠ[𝓝 (0 : J → ℝ)]
      fun z => f ((extChartAt I p.1).symm (z + extChartAt I p.1 p.1)) := by
  let := boundarylessInteriorChartedSpace I (M := W)
  let x := extChartAt I p.1 p.1
  have hT : Tendsto (fun z : J → ℝ => z + x) (𝓝 0) (𝓝 x) := by
    have hC : Continuous (fun z : J → ℝ => z + x) := continuous_id.add continuous_const
    have h := hC.continuousAt (x := (0 : J → ℝ)).tendsto
    simpa only [zero_add] using h
  filter_upwards [(boundarylessInterior_symm_chart_germ I p).comp_tendsto hT] with z hz
  exact congrArg f hz

/-- The centered Hessian and its quadratic Taylor matrix are
unchanged by passage to the boundaryless interior. -/
theorem boundarylessInterior_height_hessians (f : W → ℝ)
    (p : manifoldInteriorOpen I (M := W)) :
    letI := boundarylessInteriorChartedSpace I (M := W)
    let g := centeredMorseCoordinateFunction (I := J) (f ∘ Subtype.val) p
    let k := fun z => f ((extChartAt I p.1).symm (z + extChartAt I p.1 p.1))
    morseHessianMatrix g 0 = morseHessianMatrix k 0 ∧
      morseTaylorMatrix g 0 = morseTaylorMatrix k 0 := by
  let := boundarylessInteriorChartedSpace I (M := W)
  have h := boundarylessInterior_centeredHeight_germ I f p
  let g := centeredMorseCoordinateFunction (I := J) (f ∘ Subtype.val) p
  let k := fun z => f ((extChartAt I p.1).symm (z + extChartAt I p.1 p.1))
  have hd : fderiv ℝ (fderiv ℝ g) 0 = fderiv ℝ (fderiv ℝ k) 0 :=
    (h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  have hH : morseHessianMatrix g 0 = morseHessianMatrix k 0 := by
    unfold morseHessianMatrix
    rw [hd]
  change morseHessianMatrix g 0 = morseHessianMatrix k 0 ∧
    morseTaylorMatrix g 0 = morseTaylorMatrix k 0
  refine ⟨hH, ?_⟩
  rw [morseTaylorMatrix_zero, morseTaylorMatrix_zero, hH]

end

end Uniruledness.AbelianCover
