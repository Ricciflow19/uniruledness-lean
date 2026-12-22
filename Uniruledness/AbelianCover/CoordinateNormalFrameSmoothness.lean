import Uniruledness.AbelianCover.BlockMetricNormalGraph
import Uniruledness.AbelianCover.CoordinatePullbackConnection

/-! Smoothness of the normalized normal vectors in coordinates along a framed tube. -/

namespace Uniruledness.AbelianCover

open Function Matrix Set
open scoped BigOperators ContDiff Topology

noncomputable section

variable {I J K X V W : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 3100000 in
/-- A family of linear maps with finite-dimensional domain is smooth
if it is smooth on the vectors of a fixed basis. -/
theorem contDiffAt_clm_of_basis (b : (J → ℝ) ≃L[ℝ] V) (F : X → V →L[ℝ] W) (x : X)
    (hF : ∀ j, ContDiffAt ℝ ∞ (fun y => F y (b (Pi.single j 1))) x) :
    ContDiffAt ℝ ∞ F x := by
  let f (j : J) : V →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp b.symm.toContinuousLinearMap
  let G (y : X) := ∑ j : J, (ContinuousLinearMap.smulRightL ℝ V W (f j)) (F y (b (Pi.single j 1)))
  have hG : ContDiffAt ℝ ∞ G x := ContDiffAt.sum fun j _ =>
    (ContinuousLinearMap.smulRightL ℝ V W (f j)).contDiff.contDiffAt.comp x (hF j)
  have hEq (y : X) : G y = F y := by
    apply ContinuousLinearMap.ext
    intro v
    have hV : (∑ j : J, b.symm v j • (Pi.single j 1 : J → ℝ)) = b.symm v := by
      funext k
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, Finset.sum_ite_eq', eq_comm]
    simp only [G, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRightL_apply_apply]
    change (∑ j : J, b.symm v j • F y (b (Pi.single j 1))) = F y v
    calc
      _ = F y (b (∑ j : J, b.symm v j • (Pi.single j 1 : J → ℝ))) := by
        simp only [map_sum, map_smul]
      _ = _ := by rw [hV, b.apply_symm_apply]
  exact hG.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (hEq y).symm)

private def horizontalOrigin (x : I → ℝ) : I ⊕ J → ℝ :=
  Sum.elim x 0

private theorem horizontalOrigin_contDiff :
    ContDiff ℝ ∞ (horizontalOrigin : (I → ℝ) → I ⊕ J → ℝ) := by
  let L : (I → ℝ) →L[ℝ] (I ⊕ J → ℝ) := ContinuousLinearMap.pi fun k =>
    match k with
    | .inl i => ContinuousLinearMap.proj i
    | .inr _ => 0
  have h : (L : (I → ℝ) → I ⊕ J → ℝ) = horizontalOrigin := by
    funext x i
    cases i <;> rfl
  exact h ▸ L.contDiff

/-- The coordinate normal frame of a parametrized tubular chart,
evaluated in the target chart. -/
def coordinateTubeNormalFrame (F : (I ⊕ J → ℝ) → K → ℝ)
    (g : (K → ℝ) → Matrix K K ℝ) (b : (J → ℝ) ≃L[ℝ] V) (x : I → ℝ) :
    V →L[ℝ] K → ℝ :=
  let P := coordinateMetricPullback g F (horizontalOrigin x)
  (fderiv ℝ F (horizontalOrigin x)).comp
    ((blockMetricOrthonormalFrameCLM P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₂).comp b.symm.toContinuousLinearMap)

set_option maxHeartbeats 4500000 in
/-- Smooth coordinates and metric coefficients give a smooth family
of normalized normal frames along the zero section. -/
theorem coordinateTubeNormalFrame_contDiffAt
    (F : (I ⊕ J → ℝ) → K → ℝ) (g : (K → ℝ) → Matrix K K ℝ)
    (b : (J → ℝ) ≃L[ℝ] V) (x : I → ℝ)
    (hF : ContDiffAt ℝ ∞ F (horizontalOrigin x))
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) (F (horizontalOrigin x)))
    (hP : ∀ᶠ y in 𝓝 x, (coordinateMetricPullback g F (horizontalOrigin y)).PosDef) :
    ContDiffAt ℝ ∞ (coordinateTubeNormalFrame F g b) x := by
  let q := horizontalOrigin (I := I) (J := J)
  let P (y : I → ℝ) := coordinateMetricPullback g F (q y)
  have hQ : ContDiffAt ℝ ∞ q x := horizontalOrigin_contDiff.contDiffAt
  have hEntry (i j : I ⊕ J) : ContDiffAt ℝ ∞ (fun y => P y i j) x :=
    (coordinateMetricPullback_contDiffAt g F (q x) (by simpa using hF) hg i j).comp x hQ
  have hD : ContDiffAt ℝ ∞ (fun y => fderiv ℝ F (q y)) x :=
    (hF.fderiv_right (m := ∞) (by simp)).comp x hQ
  apply contDiffAt_clm_of_basis b
  intro j
  let v : J → ℝ := Pi.single j 1
  have hN : ContDiffAt ℝ ∞ (fun y => blockMetricOrthonormalFrame (P y).toBlocks₁₁
      (P y).toBlocks₁₂ (P y).toBlocks₂₂ v) x := by
    apply contDiffAt_pi.mpr
    intro i
    apply blockMetricOrthonormalFrame_contDiffAt
    · exact fun i k => hEntry (Sum.inl i) (Sum.inl k)
    · exact fun i k => hEntry (Sum.inl i) (Sum.inr k)
    · exact fun i k => hEntry (Sum.inr i) (Sum.inr k)
    · exact hP.mono fun y hy => by
        have hB : (P y).toBlocks₁₂ᴴ = (P y).toBlocks₂₁ := by
          ext i j
          exact congrFun (congrFun (show (P y)ᴴ = _ from hy.isHermitian.eq) (Sum.inr i)) (Sum.inl j)
        rw [hB, fromBlocks_toBlocks]
        exact hy
  have hEq (y : I → ℝ) : coordinateTubeNormalFrame F g b y (b (Pi.single j 1)) =
      fderiv ℝ F (q y) (blockMetricOrthonormalFrame (P y).toBlocks₁₁ (P y).toBlocks₁₂ (P y).toBlocks₂₂ v) := by
    unfold coordinateTubeNormalFrame
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, b.symm_apply_apply]
    rfl
  exact (hD.clm_apply hN).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => hEq y)

end

end Uniruledness.AbelianCover
