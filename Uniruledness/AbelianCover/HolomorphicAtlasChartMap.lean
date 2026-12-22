import Uniruledness.AbelianCover.HolomorphicAtlasDeRhamTwo

/-!
# Holomorphic maps in a specified complex atlas
-/

namespace Uniruledness.AbelianCover

open Filter Set ContinuousAlternatingMap
open scoped Topology

noncomputable section

variable {M N E F I J : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

variable {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph N F} {φ : M → N}

/-- A map that is holomorphic in every pair of charts at points
where the source chart and the target chart apply. -/
structure HolomorphicAtlasMap (c : I → OpenPartialHomeomorph M E)
    (d : J → OpenPartialHomeomorph N F) (φ : M → N) : Prop where
  continuous : Continuous φ
  analyticAt : ∀ i j x, x ∈ (c i).target → φ ((c i).symm x) ∈ (d j).source →
    AnalyticAt ℂ (d j ∘ φ ∘ (c i).symm) x

/-- The specialization to a map of a charted space to itself. -/
abbrev HolomorphicAtlasChartMap (c : I → OpenPartialHomeomorph M E) (φ : M → M) :=
  HolomorphicAtlasMap c c φ

variable (hφ : HolomorphicAtlasMap c d φ)
include hφ

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback of a compatible form in a fixed source chart is
independent of the target chart containing the image point. -/
theorem HolomorphicAtlasMap.pullback_eq_of_target
    (hT : ∀ j k, ∀ x ∈ ((d j).symm.trans (d k)).source, AnalyticAt ℂ ((d j).symm.trans (d k)) x)
    {n : ℕ} {ω : J → F → F [⋀^Fin n]→L[ℝ] ℝ}
    (hω : ω ∈ smoothCompatibleChartForms d (fun j k x => fderiv ℂ ((d j).symm.trans (d k)) x) n)
    (i : I) (j k : J) (x : E) (hx : x ∈ (c i).target)
    (hj : φ ((c i).symm x) ∈ (d j).source) (hk : φ ((c i).symm x) ∈ (d k).source) :
    let P := d j ∘ φ ∘ (c i).symm
    let Q := d k ∘ φ ∘ (c i).symm
    (ω j (P x)).compContinuousLinearMap (fderiv ℝ P x) =
      (ω k (Q x)).compContinuousLinearMap (fderiv ℝ Q x) := by
  let p := φ ((c i).symm x)
  let P := d j ∘ φ ∘ (c i).symm
  let Q := d k ∘ φ ∘ (c i).symm
  let T := (d j).symm.trans (d k)
  have hS : P x ∈ T.source := by
    change (d j) p ∈ (d j).target ∧ (d j).symm ((d j) p) ∈ (d k).source
    rw [(d j).left_inv hj]
    exact ⟨(d j).map_source hj, hk⟩
  have hAt : T (P x) = Q x := congrArg (d k) ((d j).left_inv hj)
  have hNear : Q =ᶠ[𝓝 x] (T : F → F) ∘ P := by
    have hp : ContinuousAt (φ ∘ (c i).symm) x :=
      hφ.continuous.continuousAt.comp ((c i).symm.continuousAt hx)
    filter_upwards [hp.eventually ((d j).open_source.eventually_mem hj)] with y hy
    change (d k) (φ ((c i).symm y)) = (d k) ((d j).symm ((d j) (φ ((c i).symm y))))
    change φ ((c i).symm y) ∈ (d j).source at hy
    rw [(d j).left_inv hy]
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
theorem HolomorphicAtlasMap.pullback_eq_of_source
    (hT : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    {n : ℕ} (ω : F → F [⋀^Fin n]→L[ℝ] ℝ)
    (i j : I) (k : J) (x : E) (hx : x ∈ ((c i).symm.trans (c j)).source)
    (hk : φ ((c i).symm x) ∈ (d k).source) :
    let T := (c i).symm.trans (c j)
    let P := d k ∘ φ ∘ (c i).symm
    let Q := d k ∘ φ ∘ (c j).symm
    (ω (P x)).compContinuousLinearMap (fderiv ℝ P x) =
      ((ω (Q (T x))).compContinuousLinearMap (fderiv ℝ Q (T x))).compContinuousLinearMap
        ((fderiv ℂ T x).restrictScalars ℝ) := by
  let T := (c i).symm.trans (c j)
  let P := d k ∘ φ ∘ (c i).symm
  let Q := d k ∘ φ ∘ (c j).symm
  have hSource : x ∈ (c i).target ∧ (c i).symm x ∈ (c j).source := hx
  have hTarget : T x ∈ (c j).target := (c j).map_source hSource.2
  have hInv : (c j).symm (T x) = (c i).symm x := (c j).left_inv hSource.2
  have hk' : φ ((c j).symm (T x)) ∈ (d k).source := by rwa [hInv]
  have hAt : Q (T x) = P x := congrArg (d k ∘ φ) hInv
  have hNear : P =ᶠ[𝓝 x] Q ∘ T := by
    filter_upwards [T.open_source.eventually_mem hx] with y hy
    have hy' : (c i).symm y ∈ (c j).source := hy.2
    exact (congrArg (d k ∘ φ) ((c j).left_inv hy')).symm
  have hDQ : DifferentiableAt ℝ Q (T x) := (hφ.analyticAt j k (T x) hTarget hk').differentiableAt.restrictScalars ℝ
  have hDT := (hT i j x hx).differentiableAt
  have hD : fderiv ℝ P x = (fderiv ℝ Q (T x)).comp (fderiv ℝ T x) :=
    (hNear.fderiv_eq (𝕜 := ℝ)).trans (fderiv_comp x hDQ (hDT.restrictScalars ℝ))
  change (ω (P x)).compContinuousLinearMap (fderiv ℝ P x) =
    ((ω (Q (T x))).compContinuousLinearMap (fderiv ℝ Q (T x))).compContinuousLinearMap
      ((fderiv ℂ T x).restrictScalars ℝ)
  rw [hAt, ← hDT.fderiv_restrictScalars ℝ, hD]
  rfl

omit hφ in
alias HolomorphicAtlasChartMap.pullback_eq_of_target := HolomorphicAtlasMap.pullback_eq_of_target

omit hφ in
alias HolomorphicAtlasChartMap.pullback_eq_of_source := HolomorphicAtlasMap.pullback_eq_of_source

end

end Uniruledness.AbelianCover
