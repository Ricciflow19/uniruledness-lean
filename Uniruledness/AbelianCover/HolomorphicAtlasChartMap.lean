import Uniruledness.AbelianCover.HolomorphicAtlasDeRhamTwo

/-!
# Holomorphic maps in a specified complex atlas
-/

namespace Uniruledness.AbelianCover

open Filter Set ContinuousAlternatingMap
open scoped Topology

noncomputable section

variable {M E I : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

variable {c : I → OpenPartialHomeomorph M E} {φ : M → M}

/-- A map that is holomorphic in every pair of charts at points
where the source chart and the target chart apply. -/
structure HolomorphicAtlasChartMap (c : I → OpenPartialHomeomorph M E) (φ : M → M) : Prop where
  continuous : Continuous φ
  analyticAt : ∀ i j x, x ∈ (c i).target → φ ((c i).symm x) ∈ (c j).source →
    AnalyticAt ℂ (c j ∘ φ ∘ (c i).symm) x

variable (hφ : HolomorphicAtlasChartMap c φ)
include hφ

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback of a compatible form in a fixed source chart is
independent of the target chart containing the image point. -/
theorem HolomorphicAtlasChartMap.pullback_eq_of_target
    (hT : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    {n : ℕ} {ω : I → E → E [⋀^Fin n]→L[ℝ] ℝ}
    (hω : ω ∈ smoothCompatibleChartForms c (fun i j x => fderiv ℂ ((c i).symm.trans (c j)) x) n)
    (i j k : I) (x : E) (hx : x ∈ (c i).target)
    (hj : φ ((c i).symm x) ∈ (c j).source) (hk : φ ((c i).symm x) ∈ (c k).source) :
    let P := c j ∘ φ ∘ (c i).symm
    let Q := c k ∘ φ ∘ (c i).symm
    (ω j (P x)).compContinuousLinearMap (fderiv ℝ P x) =
      (ω k (Q x)).compContinuousLinearMap (fderiv ℝ Q x) := by
  let p := φ ((c i).symm x)
  let P := c j ∘ φ ∘ (c i).symm
  let Q := c k ∘ φ ∘ (c i).symm
  let T := (c j).symm.trans (c k)
  have hS : P x ∈ T.source := by
    change (c j) p ∈ (c j).target ∧ (c j).symm ((c j) p) ∈ (c k).source
    rw [(c j).left_inv hj]
    exact ⟨(c j).map_source hj, hk⟩
  have hAt : T (P x) = Q x := congrArg (c k) ((c j).left_inv hj)
  have hNear : Q =ᶠ[𝓝 x] (T : E → E) ∘ P := by
    have hp : ContinuousAt (φ ∘ (c i).symm) x :=
      hφ.continuous.continuousAt.comp ((c i).symm.continuousAt hx)
    filter_upwards [hp.eventually ((c j).open_source.eventually_mem hj)] with y hy
    change (c k) (φ ((c i).symm y)) = (c k) ((c j).symm ((c j) (φ ((c i).symm y))))
    change φ ((c i).symm y) ∈ (c j).source at hy
    rw [(c j).left_inv hy]
  have hDP : DifferentiableAt ℝ P x := (hφ.analyticAt i j x hx hj).differentiableAt.restrictScalars ℝ
  have hDT := (hT j k (P x) hS).differentiableAt
  have hD : fderiv ℝ Q x = (fderiv ℝ T (P x)).comp (fderiv ℝ P x) :=
    (hNear.fderiv_eq (𝕜 := ℝ)).trans (fderiv_comp x (hDT.restrictScalars ℝ) hDP)
  have hForm := smoothCompatibleChartForms_pullback hω j k (P x) hS
  change ω j (P x) = (ω k (T (P x))).compContinuousLinearMap
    ((fderiv ℂ T (P x)).restrictScalars ℝ) at hForm
  change (ω j (P x)).compContinuousLinearMap (fderiv ℝ P x) =
    (ω k (Q x)).compContinuousLinearMap (fderiv ℝ Q x)
  rw [hForm, hAt, ← hDT.fderiv_restrictScalars ℝ, hD]
  rfl

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Changing the source chart pulls a fixed target expression back
by the derivative of the source chart transition. -/
theorem HolomorphicAtlasChartMap.pullback_eq_of_source
    (hT : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    {n : ℕ} (ω : E → E [⋀^Fin n]→L[ℝ] ℝ)
    (i j k : I) (x : E) (hx : x ∈ ((c i).symm.trans (c j)).source)
    (hk : φ ((c i).symm x) ∈ (c k).source) :
    let T := (c i).symm.trans (c j)
    let P := c k ∘ φ ∘ (c i).symm
    let Q := c k ∘ φ ∘ (c j).symm
    (ω (P x)).compContinuousLinearMap (fderiv ℝ P x) =
      ((ω (Q (T x))).compContinuousLinearMap (fderiv ℝ Q (T x))).compContinuousLinearMap
        ((fderiv ℂ T x).restrictScalars ℝ) := by
  let T := (c i).symm.trans (c j)
  let P := c k ∘ φ ∘ (c i).symm
  let Q := c k ∘ φ ∘ (c j).symm
  have hSource : x ∈ (c i).target ∧ (c i).symm x ∈ (c j).source := hx
  have hTarget : T x ∈ (c j).target := (c j).map_source hSource.2
  have hInv : (c j).symm (T x) = (c i).symm x := (c j).left_inv hSource.2
  have hk' : φ ((c j).symm (T x)) ∈ (c k).source := by rwa [hInv]
  have hAt : Q (T x) = P x := congrArg (c k ∘ φ) hInv
  have hNear : P =ᶠ[𝓝 x] Q ∘ T := by
    filter_upwards [T.open_source.eventually_mem hx] with y hy
    have hy' : (c i).symm y ∈ (c j).source := hy.2
    exact (congrArg (c k ∘ φ) ((c j).left_inv hy')).symm
  have hDQ : DifferentiableAt ℝ Q (T x) := (hφ.analyticAt j k (T x) hTarget hk').differentiableAt.restrictScalars ℝ
  have hDT := (hT i j x hx).differentiableAt
  have hD : fderiv ℝ P x = (fderiv ℝ Q (T x)).comp (fderiv ℝ T x) :=
    (hNear.fderiv_eq (𝕜 := ℝ)).trans (fderiv_comp x hDQ (hDT.restrictScalars ℝ))
  change (ω (P x)).compContinuousLinearMap (fderiv ℝ P x) =
    ((ω (Q (T x))).compContinuousLinearMap (fderiv ℝ Q (T x))).compContinuousLinearMap
      ((fderiv ℂ T x).restrictScalars ℝ)
  rw [hAt, ← hDT.fderiv_restrictScalars ℝ, hD]
  rfl

end

end Uniruledness.AbelianCover
