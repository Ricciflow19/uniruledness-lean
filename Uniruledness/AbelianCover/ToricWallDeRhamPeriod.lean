import Uniruledness.AbelianCover.NormalizationCoordinateWallGluing
import Uniruledness.AbelianCover.ToricComplexAnalyticManifold
import Uniruledness.AbelianCover.AtlasDeRhamCurvaturePairing
import Uniruledness.AbelianCover.WallExactTwoFormArea
import Uniruledness.AbelianCover.RealOneOneChartClasses

/-!
# Integration on the actual invariant wall curves of the toric seed
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap ContinuousLinearMap Filter MeasureTheory Metric Set Uniruledness.AppendixA
open scoped BigOperators ContDiff Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev C := toricComplexVertexChart
private abbrev A (i j : MaximalChart) (x : V) := fderiv ℂ ((C i).symm.trans (C j)) x
private abbrev Forms := closedChartTwoForms C A
private abbrev Cohomology := AtlasDeRhamTwo C A
private abbrev L (w : WallIndex) (e : Fin 2) := wallComplexAffineAxis w e
private abbrev Lr (w : WallIndex) (e : Fin 2) := (L w e).restrictScalars ℝ

/-- The ordinary toric vertex chart has all affine coordinates as target. -/
theorem toricComplexVertexChart_target_univ (i : MaximalChart) : (C i).target = univ := by
  apply Set.eq_univ_of_forall
  intro z
  have hSource : toricComplexVertexMap i z ∈ (C i).source :=
    (toricComplexVertexChart_source i).symm ▸ mem_range_self z
  have h := (C i).map_source hSource
  rwa [toricComplexVertexChart_apply_vertexMap i z] at h

private theorem mem_vertexTarget (i : MaximalChart) (z : V) : z ∈ (C i).target := by
  rw [toricComplexVertexChart_target_univ]
  trivial

private theorem wallTransition_source (w : WallIndex) (z : ℂ) (hz : z ≠ 0) :
    L w 0 z ∈ ((C (wallChart w 0)).symm.trans (C (wallChart w 1))).source := by
  have h := toricWallAffineParametrization_inv w z hz
  change toricComplexVertexMap (wallChart w 0) (L w 0 z) = toricComplexVertexMap (wallChart w 1) (L w 1 z⁻¹) at h
  refine ⟨mem_vertexTarget _ _,?_⟩
  change toricComplexVertexMap (wallChart w 0) (L w 0 z) ∈ (C (wallChart w 1)).source
  rw [h,toricComplexVertexChart_source]
  exact mem_range_self _

private theorem wallTransition_apply (w : WallIndex) (z : ℂ) (hz : z ≠ 0) :
    ((C (wallChart w 0)).symm.trans (C (wallChart w 1))) (L w 0 z) = L w 1 z⁻¹ := by
  have h := toricWallAffineParametrization_inv w z hz
  change toricComplexVertexMap (wallChart w 0) (L w 0 z) = toricComplexVertexMap (wallChart w 1) (L w 1 z⁻¹) at h
  change C (wallChart w 1) (toricComplexVertexMap (wallChart w 0) (L w 0 z)) = _
  rw [h,toricComplexVertexChart_apply_vertexMap]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem wallTransition_derivative (w : WallIndex) (z : ℂ) (hz : z ≠ 0) :
    let F := (C (wallChart w 0)).symm.trans (C (wallChart w 1))
    ((fderiv ℂ F (L w 0 z)).restrictScalars ℝ).comp (Lr w 0) =
      (Lr w 1).comp (fderiv ℝ (fun y : ℂ => y⁻¹) z) := by
  let F := (C (wallChart w 0)).symm.trans (C (wallChart w 1))
  have hNear : (F : V → V) ∘ L w 0 =ᶠ[𝓝 z] fun y => L w 1 y⁻¹ := by
    filter_upwards [(isOpen_ne : IsOpen {y : ℂ | y ≠ 0}).eventually_mem hz] with y hy
    exact wallTransition_apply w y hy
  have hF : HasFDerivAt (F : V → V) ((fderiv ℂ F (L w 0 z)).restrictScalars ℝ) (L w 0 z) :=
    (toricComplexVertexChart_transition_analyticAt (wallChart w 0) (wallChart w 1) (L w 0 z)
      (wallTransition_source w z hz)).differentiableAt.hasFDerivAt.restrictScalars ℝ
  have hLeft : fderiv ℝ ((F : V → V) ∘ L w 0) z =
      ((fderiv ℂ F (L w 0 z)).restrictScalars ℝ).comp (Lr w 0) :=
    (hF.comp z (Lr w 0).hasFDerivAt).fderiv
  have hInv := (hasFDerivAt_inv hz).restrictScalars ℝ
  have hRight : fderiv ℝ (fun y : ℂ => L w 1 y⁻¹) z =
      (Lr w 1).comp (fderiv ℝ (fun y : ℂ => y⁻¹) z) := by
    rw [hInv.fderiv]
    exact ((Lr w 1).hasFDerivAt.comp z hInv).fderiv
  change ((fderiv ℂ F (L w 0 z)).restrictScalars ℝ).comp (Lr w 0) = _
  exact hLeft.symm.trans (hNear.fderiv_eq.trans hRight)

private def wallAreaDensity (w : WallIndex) (η : Forms) (e : Fin 2) (z : ℂ) : ℝ :=
  ((η.val (wallChart w e) (L w e z)).compContinuousLinearMap (Lr w e)) ![1,Complex.I]

private theorem wallAreaDensity_continuous (w : WallIndex) (η : Forms) (e : Fin 2) : Continuous (wallAreaDensity w η e) := by
  have h := (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η) (wallChart w e)).continuousOn
  rw [toricComplexVertexChart_target_univ,continuousOn_univ] at h
  let f : (V [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousAlternatingMap.apply ℝ V ℝ (fun j => Lr w e (![1,Complex.I] j))
  exact f.continuous.comp (h.comp (L w e).continuous)

private theorem wallAreaDensity_integrable (w : WallIndex) (η : Forms) (e : Fin 2) :
    IntegrableOn (wallAreaDensity w η e) (ball (0 : ℂ) 1) :=
  ((wallAreaDensity_continuous w η e).continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall

private def closedWallPeriod (w : WallIndex) : Forms →ₗ[ℝ] ℝ where
  toFun η := ∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1, wallAreaDensity w η e z
  map_add' η ξ := by
    change (∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1, wallAreaDensity w (η + ξ) e z) =
      (∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1, wallAreaDensity w η e z) +
        ∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1, wallAreaDensity w ξ e z
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [← integral_add (wallAreaDensity_integrable w η e) (wallAreaDensity_integrable w ξ e)]
    rfl
  map_smul' a η := by
    change (∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1, wallAreaDensity w (a • η) e z) =
      a * (∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1, wallAreaDensity w η e z)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [← integral_const_mul]
    rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem closedWallPeriod_eq_zero_of_exact (w : WallIndex) (η : Forms)
    (hη : η ∈ exactChartTwoForms C A) : closedWallPeriod w η = 0 := by
  obtain ⟨α,hα⟩ := hη
  let E := ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)
  let θ (i : MaximalChart) (x : V) := E.symm (α.val i x)
  have hθ (i : MaximalChart) : ContDiffOn ℝ 1 (θ i) (C i).target :=
    E.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      ((smoothCompatibleChartForms_smooth α.property i).of_le (by simp))
  have hθForm (i j : MaximalChart) (x : V) (hx : x ∈ ((C i).symm.trans (C j)).source) :
      θ i x = (θ j (((C i).symm.trans (C j)) x)).comp ((A i j x).restrictScalars ℝ) := by
    ext v
    have hPull := smoothCompatibleChartForms_pullback α.property i j x hx
    exact congrArg (fun a : V [⋀^Fin 1]→L[ℝ] ℝ => a (fun _ => v)) hPull
  have hD (i : MaximalChart) (x : V) (hx : x ∈ (C i).target) :
      η.val i x = extDeriv (fun y => ofSubsingleton ℝ V ℝ (0 : Fin 1) (θ i y)) x := by
    have hOne : (fun y => ofSubsingleton ℝ V ℝ 0 (θ i y)) = α.val i := by
      funext y
      exact E.apply_symm_apply (α.val i y)
    rw [hOne]
    exact hα i x hx
  let ψ (e : Fin 2) (z : ℂ) := (θ (wallChart w e) (L w e z)).comp (Lr w e)
  have hSmooth (e : Fin 2) : ContDiff ℝ 1 (ψ e) := by
    have h := hθ (wallChart w e)
    rw [toricComplexVertexChart_target_univ,contDiffOn_univ] at h
    let P : (V →L[ℝ] ℝ) →L[ℝ] (ℂ →L[ℝ] ℝ) := (compL ℝ ℂ V ℝ).flip (Lr w e)
    exact P.contDiff.comp (h.comp (Lr w e).contDiff)
  have hGlue (z : ℂ) (hz : z ∈ sphere 0 1) :
      ψ 0 z = (ψ 1 z⁻¹).comp (fderiv ℝ (fun y : ℂ => y⁻¹) z) := by
    have hz₀ : z ≠ 0 := by rintro rfl; simpa using hz
    have h := hθForm (wallChart w 0) (wallChart w 1) (L w 0 z) (wallTransition_source w z hz₀)
    rw [wallTransition_apply w z hz₀] at h
    change (θ (wallChart w 0) (L w 0 z)).comp (Lr w 0) = _
    rw [h,ContinuousLinearMap.comp_assoc,wallTransition_derivative w z hz₀]
    rfl
  have hZero := wall_unitDisks_integral_extDeriv_sum_eq_zero (hSmooth 0) (hSmooth 1) hGlue
  have hDensity (e : Fin 2) (z : ℂ) : wallAreaDensity w η e z =
      extDeriv (fun y => ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) (ψ e y)) z ![1,Complex.I] := by
    let i := wallChart w e
    let F (x : V) := ofSubsingleton ℝ V ℝ (0 : Fin 1) (θ i x)
    have hAt : η.val i (L w e z) = extDeriv F (L w e z) := by
      exact hD i (L w e z) (mem_vertexTarget i _)
    have hθAt := (hθ i).contDiffAt ((C i).open_target.mem_nhds (mem_vertexTarget i (L w e z)))
    let P := (ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv
    have hF : DifferentiableAt ℝ F (L w e z) := P.differentiableAt.comp _ (hθAt.differentiableAt (by norm_num))
    have hFunc : (fun y => ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) (ψ e y)) =
        fun y => (F (L w e y)).compContinuousLinearMap (fderiv ℝ (L w e) y) := by
      funext y
      rw [((L w e).hasFDerivAt.restrictScalars ℝ).fderiv]
      rfl
    have hL : ContDiffAt ℝ 2 (L w e : ℂ → V) z := (Lr w e).contDiff.contDiffAt
    rw [hFunc,extDeriv_pullback hF hL (by simp)]
    rw [((L w e).hasFDerivAt.restrictScalars ℝ).fderiv]
    change ((η.val i (L w e z)).compContinuousLinearMap (Lr w e)) ![1,Complex.I] = _
    rw [hAt]
  change (∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1, wallAreaDensity w η e z) = 0
  simp_rw [hDensity]
  rwa [Fin.sum_univ_two]

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Integration on each actual invariant wall is a well-defined real
linear functional on the toric complex de Rham classes. -/
def toricWallDeRhamPeriod (w : WallIndex) : Cohomology →ₗ[ℝ] ℝ :=
  Submodule.liftQ (R := ℝ) (M := Forms) (exactChartTwoForms C A) (τ₁₂ := RingHom.id ℝ) (closedWallPeriod w)
    (fun _ hη => LinearMap.mem_ker.mpr (closedWallPeriod_eq_zero_of_exact w _ hη))

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricWallDeRhamPeriod_mk (w : WallIndex) (η : Forms) :
    toricWallDeRhamPeriod w (Submodule.Quotient.mk η) = ∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1,
      ((η.val (wallChart w e) (L w e z)).compContinuousLinearMap (Lr w e)) ![1,Complex.I] := rfl

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every Kähler class has positive period on each invariant wall. -/
theorem toricWallDeRhamPeriod_pos_of_kahler (w : WallIndex) (a : Cohomology) (ha : a ∈ kahlerChartClasses C A) :
    0 < toricWallDeRhamPeriod w a := by
  obtain ⟨η, _, hP, hEq⟩ := ha
  rw [← hEq,toricWallDeRhamPeriod_mk,Fin.sum_univ_two]
  have h (e : Fin 2) : 0 < ∫ z in ball (0 : ℂ) 1, wallAreaDensity w η e z := by
    have hPos (z : ℂ) : 0 < wallAreaDensity w η e z := by
      have hp := wallComplexAffineAxis_positive_area w e (hP (wallChart w e) (L w e z) (mem_vertexTarget (wallChart w e) (L w e z))) z
      rw [((L w e).hasFDerivAt.restrictScalars ℝ).fderiv] at hp
      exact hp
    have hAE : 0 ≤ᵐ[volume.restrict (ball (0 : ℂ) 1)] wallAreaDensity w η e :=
      Filter.Eventually.of_forall fun z => (hPos z).le
    apply (setIntegral_pos_iff_support_of_nonneg_ae hAE (wallAreaDensity_integrable w η e)).mpr
    have hInc : ball (0 : ℂ) 1 ⊆ Function.support (wallAreaDensity w η e) ∩ ball (0 : ℂ) 1 :=
      fun z hz => ⟨(hPos z).ne',hz⟩
    have hBall : (ball (0 : ℂ) 1).Nonempty := ⟨0,by simp⟩
    exact (isOpen_ball.measure_pos (μ := volume) hBall).trans_le (measure_mono hInc)
  exact add_pos (h 0) (h 1)

end
end Uniruledness.AbelianCover
