import Uniruledness.AbelianCover.MorseIndexUnderCoordinateChange
import Uniruledness.AbelianCover.MorseHessianChangeCoordinates
import Uniruledness.AbelianCover.ManifoldRegularHeightChart

/-! Compute the preferred Morse index from the diagonal
Hessian of a smooth local chart. -/

namespace Uniruledness.AbelianCover

open Filter Function Matrix Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I K M : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev J (ι : Type) [Fintype ι] := 𝓘(ℝ, ι → ℝ)

set_option maxHeartbeats 8900000 in
/-- A nondegenerate diagonal Hessian in smooth local
coordinates gives the same Morse index in the preferred chart. -/
theorem morseIndex_eq_of_diagonal_chart_germ
    (f : M → ℝ)
    (T : OpenPartialHomeomorph (K → ℝ) M)
    (hT : ContMDiffOn (J K) (J I) ∞ T T.source)
    (hTi : ContMDiffOn (J I) (J K) ∞ T.symm T.target)
    {z : K → ℝ} (hz : z ∈ T.source)
    (f₀ : (K → ℝ) → ℝ) (hf₀ : ContDiffAt ℝ 2 f₀ z) (hReg : fderiv ℝ f₀ z = 0)
    (hGerm : f ∘ T =ᶠ[𝓝 z] f₀)
    (d : K → ℝ) (hD : morseHessianMatrix f₀ z = Matrix.diagonal d) (hd : ∀ i, d i ≠ 0) :
    IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f (T z)) 0).det ∧
      morseCriticalIndex (I := I) f (T z) = {i | d i < 0}.ncard := by
  let p := T z
  let c := chartAt (I → ℝ) p
  let y := c p
  have hp : p ∈ c.source := mem_chart_source _ _
  have hY : y ∈ c.target := c.map_source hp
  let C : PartialDiffeomorph (J I) (J I) M (I → ℝ) ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := contMDiffOn_chart
      contMDiffOn_invFun := contMDiffOn_chart_symm }
  let B : PartialDiffeomorph (J K) (J I) (K → ℝ) M ∞ :=
    { toPartialEquiv := T.toPartialEquiv
      open_source := T.open_source
      open_target := T.open_target
      contMDiffOn_toFun := hT
      contMDiffOn_invFun := hTi }
  let P := C.symm.trans B.symm
  have hyP : y ∈ P.source := ⟨hY, by change c.symm y ∈ T.target; rw [c.left_inv hp]; exact T.map_source hz⟩
  let e (v : I → ℝ) : K → ℝ := P (v + y)
  have he₀ : e 0 = z := by
    change T.symm (c.symm (0 + y)) = z
    rw [zero_add, c.left_inv hp, show p = T z from rfl, T.left_inv hz]
  have hP : ContDiffAt ℝ ∞ P y :=
    (contMDiffAt_iff_contDiffAt.mp (P.contMDiffOn_toFun.contMDiffAt (P.open_source.mem_nhds hyP)))
  have hE : ContDiffAt ℝ 2 e 0 := by
    have he : ContDiffAt ℝ ∞ P (0 + y) := by rw [zero_add]; exact hP
    exact (he.comp 0 (contDiff_id.add contDiff_const).contDiffAt).of_le (by simp)
  obtain ⟨L₀, hL₀⟩ := (P.isLocalDiffeomorphAt _ _ _ hyP).isInvertible_mfderiv (by simp)
  let L : (I → ℝ) ≃L[ℝ] (K → ℝ) := L₀
  have hL : (mfderiv (J I) (J K) P y : (I → ℝ) →L[ℝ] (K → ℝ)) = L.toContinuousLinearMap :=
    hL₀.symm
  have hL' : fderiv ℝ e 0 = L.toContinuousLinearMap := by
    change fderiv ℝ (fun v : I → ℝ => P (v + y)) 0 = _
    rw [fderiv_comp_add_right, zero_add]
    exact (mfderiv_eq_fderiv (f := P) (x := y)).symm.trans hL
  let H := centeredMorseCoordinateFunction (I := I) f p
  have hEq : H =ᶠ[𝓝 (0 : I → ℝ)] f₀ ∘ e := by
    have hNear : ∀ᶠ v : I → ℝ in 𝓝 0, v + y ∈ P.source := by
      apply (continuous_id.add continuous_const).continuousAt.eventually
      simpa using P.open_source.eventually_mem hyP
    have hE' : ContinuousAt e (0 : I → ℝ) := hE.continuousAt
    have hAt : Tendsto e (𝓝 (0 : I → ℝ)) (𝓝 z) := by
      rw [← he₀]
      exact hE'
    filter_upwards [hNear, hAt.eventually hGerm] with v hv he
    have hZ : c.symm (v + y) ∈ T.target := hv.2
    change f (c.symm (v + y)) = f₀ (e v)
    change f (T (T.symm (c.symm (v + y)))) = f₀ (e v) at he
    rw [T.right_inv hZ] at he
    exact he
  have hf₀' : ContDiffAt ℝ 2 f₀ (e 0) := he₀.symm ▸ hf₀
  have hReg' : fderiv ℝ f₀ (e 0) = 0 := he₀.symm ▸ hReg
  have hH : ContDiffAt ℝ 2 H 0 := (hf₀'.comp 0 hE).congr_of_eventuallyEq hEq
  let A := morseHessianMatrix H 0
  have hPair (u v : I → ℝ) :
      u ⬝ᵥ (A *ᵥ v) = (L u) ⬝ᵥ (diagonal d *ᵥ (L v)) := by
    change u ⬝ᵥ (morseHessianMatrix H 0 *ᵥ v) = _
    rw [morseHessianMatrix_congr_of_eventuallyEq hEq, morseHessianMatrix_pair,
      secondFDeriv_comp_at_critical hf₀' hE hReg', hL', he₀, ← morseHessianMatrix_pair, hD]
    rfl
  have hDet : IsUnit A.det := by
    apply (Matrix.isUnit_iff_isUnit_det A).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro u v huv
    apply L.injective
    funext i
    obtain ⟨k, hk⟩ := L.surjective (Pi.single i 1)
    have he : k ⬝ᵥ (A *ᵥ u) = k ⬝ᵥ (A *ᵥ v) := by rw [huv]
    rw [hPair k u, hPair k v, hk, single_dotProduct, single_dotProduct, mulVec_diagonal, mulVec_diagonal] at he
    exact mul_left_cancel₀ (hd i) (by simpa only [one_mul] using he)
  let Q := morseTaylorMatrix H 0
  have hQ : Q = (2 : ℝ)⁻¹ • A := morseTaylorMatrix_zero H
  have hSymm : Q.IsSymm := by
    rw [hQ]
    exact (morseHessianMatrix_isSymm H 0 hH).smul _
  have hQD : IsUnit Q.det := by
    rw [hQ, Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ)⁻¹ ≠ 0)).pow _).mul hDet
  have hWeights (v : I → ℝ) :
      v ⬝ᵥ (Q *ᵥ v) = ∑ i, ((2 : ℝ)⁻¹ * d i) * (L v i)^2 := by
    rw [hQ, smul_mulVec, dotProduct_smul, hPair, dotProduct, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mulVec_diagonal]
    ring
  change IsUnit A.det ∧ morseCriticalIndex (I := I) f p = _
  refine ⟨hDet, ?_⟩
  have hCount := morse_negative_eigenvalue_card_of_diagonal_coordinates Q hSymm hQD
    (fun i => (2 : ℝ)⁻¹ * d i) L.toLinearEquiv hWeights
  unfold morseCriticalIndex
  rw [dite_eq_left (show (morseTaylorMatrix H 0).IsSymm from hSymm)]
  exact hCount.trans (congrArg Set.ncard (Set.ext fun i => by
    change (2 : ℝ)⁻¹ * d i < 0 ↔ d i < 0
    constructor <;> intro hi <;> linarith))

end

end Uniruledness.AbelianCover
