import Uniruledness.AbelianCover.ZeroSectionLocalDiffeomorph
import Uniruledness.AbelianCover.SmoothSphereNormalization
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Interpolate two tubular chart germs while fixing their common zero section. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]

private abbrev Sphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev Model (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev Tube (E V : Type*) [NormedAddCommGroup E] := Sphere E × V
private abbrev TimeTube (E V : Type*) [NormedAddCommGroup E] := (ℝ × Sphere E) × V
private abbrev TubeModel (m : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  (𝓡 m).prod (Model V)
private abbrev TimeTubeModel (m : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ((Model ℝ).prod (𝓡 m)).prod (Model V)

private def timeTubeForget (z : TimeTube E V) : Tube E V := (z.1.2, z.2)

private def tubeBlendDirection (T : OpenPartialHomeomorph (Tube E V) (Tube E V)) (z : TimeTube E V) : E :=
  (1 - Real.smoothTransition z.1.1) • (z.1.2 : E) +
    Real.smoothTransition z.1.1 • ((T (timeTubeForget z)).1 : E)

/-- Interpolate a chart transition with the identity. Normalize the
base component back to the sphere and interpolate the disk vector linearly. -/
def tubularChartInterpolation (T : OpenPartialHomeomorph (Tube E V) (Tube E V))
    (z : TimeTube E V) : TimeTube E V :=
  ((z.1.1, sphereNormalize z.1.2 (tubeBlendDirection T z)),
    (1 - Real.smoothTransition z.1.1) • z.2 + Real.smoothTransition z.1.1 • (T (timeTubeForget z)).2)

theorem tubularChartInterpolation_zero_time (T : OpenPartialHomeomorph (Tube E V) (Tube E V))
    (p : Sphere E) (v : V) :
    tubularChartInterpolation T ((0, p), v) = ((0, p), v) := by
  simp [tubularChartInterpolation, tubeBlendDirection, Real.smoothTransition.zero]

theorem tubularChartInterpolation_one_time (T : OpenPartialHomeomorph (Tube E V) (Tube E V))
    (p : Sphere E) (v : V) :
    tubularChartInterpolation T ((1, p), v) = ((1, (T (p, v)).1), (T (p, v)).2) := by
  simp [tubularChartInterpolation, tubeBlendDirection, timeTubeForget, Real.smoothTransition.one]

theorem tubularChartInterpolation_fixedZeroSection (T : OpenPartialHomeomorph (Tube E V) (Tube E V))
    (hZero : ∀ p : Sphere E, T (p, 0) = (p, 0)) (t : ℝ) (p : Sphere E) :
    tubularChartInterpolation T ((t, p), 0) = ((t, p), 0) := by
  have hBase : tubeBlendDirection T ((t, p), (0 : V)) = (p : E) := by
    unfold tubeBlendDirection
    rw [show timeTubeForget ((t, p), (0 : V)) = (p, 0) from rfl, hZero, ← add_smul]
    simp
  simp [tubularChartInterpolation, timeTubeForget, hZero, hBase]

set_option maxHeartbeats 5000000 in
private theorem tubeBlend_contMDiffAt (T : OpenPartialHomeomorph (Tube E V) (Tube E V))
    (hT : ContMDiffOn (TubeModel m V) (TubeModel m V) ∞ T T.source)
    {z : TimeTube E V} (hz : timeTubeForget z ∈ T.source) :
    ContMDiffAt (TimeTubeModel m V) (Model E) ∞ (tubeBlendDirection T) z ∧
    ContMDiffAt (TimeTubeModel m V) (Model V) ∞
      (fun w => (tubularChartInterpolation T w).2) z := by
  have hForget : ContMDiff (TimeTubeModel m V) (TubeModel m V) ∞ (timeTubeForget (E := E) (V := V)) :=
    (contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd
  have hTz := (hT.contMDiffAt (T.open_source.mem_nhds hz)).comp z (hForget z)
  have hTime : ContMDiffAt (TimeTubeModel m V) (Model ℝ) ∞ (fun z : TimeTube E V => z.1.1) z :=
    contMDiffAt_fst.comp z contMDiffAt_fst
  have hTransition : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hSmooth := hTransition.contMDiff.contMDiffAt.comp z hTime
  have hCompl := (contMDiffAt_const (c := (1 : ℝ))).sub hSmooth
  have hSphere (q : Sphere E) : ContMDiffAt (𝓡 m) (Model E) ∞ (Subtype.val : Sphere E → E) q :=
    (contMDiff_coe_sphere (n := m)).contMDiffAt
  have hP : ContMDiffAt (TimeTubeModel m V) (Model E) ∞ (fun y : TimeTube E V => (y.1.2 : E)) z :=
    (hSphere z.1.2).comp z (contMDiffAt_snd.comp z contMDiffAt_fst)
  have hQ : ContMDiffAt (TimeTubeModel m V) (Model E) ∞
      (fun y : TimeTube E V => ((T (timeTubeForget y)).1 : E)) z :=
    (hSphere (T (timeTubeForget z)).1).comp z (contMDiffAt_fst.comp z hTz)
  have hW : ContMDiffAt (TimeTubeModel m V) (Model V) ∞ (fun y : TimeTube E V => (T (timeTubeForget y)).2) z :=
    contMDiffAt_snd.comp z hTz
  exact ⟨(hCompl.smul hP).add (hSmooth.smul hQ), (hCompl.smul contMDiffAt_snd).add (hSmooth.smul hW)⟩

/-- The vertical derivative of a tube transition at the zero section. -/
def tubularTransitionVerticalDerivative (T : Tube E V → Tube E V) (p : Sphere E) : V →L[ℝ] V :=
  fderiv ℝ (fun w => (T (p, w)).2) 0

set_option maxHeartbeats 5600000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Linear interpolation of vertical differentials, when injective,
gives a smooth local diffeomorphism along the zero section throughout
the interpolation of the tubular charts. -/
theorem tubularChartInterpolation_isLocalDiffeomorphAt
    (T : OpenPartialHomeomorph (Tube E V) (Tube E V))
    (hT : ContMDiffOn (TubeModel m V) (TubeModel m V) ∞ T T.source)
    (hSource : ∀ p : Sphere E, (p, 0) ∈ T.source)
    (hZero : ∀ p : Sphere E, T (p, 0) = (p, 0))
    (hInjective : ∀ (p : Sphere E) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      Function.Injective (fun v : V =>
        (1 - s) • v + s • tubularTransitionVerticalDerivative T p v))
    (t : ℝ) (p : Sphere E) :
    IsLocalDiffeomorphAt (TimeTubeModel m V) (TimeTubeModel m V) ∞ (tubularChartInterpolation T) ((t, p), 0) := by
  let J := TimeTubeModel m V
  let F := tubularChartInterpolation T
  let D₀ := timeTubeForget ⁻¹' T.source
  let D := D₀ ∩ (tubeBlendDirection T) ⁻¹' ({0} : Set E)ᶜ
  have hD₀ : IsOpen D₀ := T.open_source.preimage
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hDir : ContMDiffOn J (Model E) ∞ (tubeBlendDirection T) D₀ :=
    fun z hz => (tubeBlend_contMDiffAt T hT hz).1.contMDiffWithinAt
  have hD : IsOpen D := hDir.continuousOn.isOpen_inter_preimage hD₀ isOpen_compl_singleton
  have hSm : ContMDiffOn J J ∞ F D := by
    intro z hz
    have hSm := tubeBlend_contMDiffAt T hT hz.1
    have hNorm : ContMDiffAt J (𝓡 m) ∞ (fun w => sphereNormalize w.1.2 (tubeBlendDirection T w)) z := by
      have h := (sphereNormalize_contMDiffAt (m := m) z.1.2 hz.2).comp z hSm.1
      apply h.congr_of_eventuallyEq
      filter_upwards [hD.eventually_mem hz] with y hy
      have hy₀ : tubeBlendDirection T y ≠ 0 := hy.2
      change sphereNormalize y.1.2 (tubeBlendDirection T y) =
        sphereNormalize z.1.2 (tubeBlendDirection T y)
      simp only [sphereNormalize, dite_eq_right hy₀]
    have hT₀ : ContMDiffAt J (Model ℝ) ∞ (fun w : TimeTube E V => w.1.1) z :=
      contMDiffAt_fst.comp z contMDiffAt_fst
    exact ((hT₀.prodMk hNorm).prodMk hSm.2).contMDiffWithinAt
  have hVec : tubeBlendDirection T ((t, p), (0 : V)) = (p : E) := by
    unfold tubeBlendDirection
    rw [show timeTubeForget ((t, p), (0 : V)) = (p, 0) from rfl, hZero, ← add_smul]
    simp
  have hP : ((t, p), (0 : V)) ∈ D := by
    refine ⟨hSource p, ?_⟩
    change tubeBlendDirection T ((t, p), (0 : V)) ≠ 0
    rw [hVec]
    exact ne_zero_of_mem_unit_sphere p
  let α := Real.smoothTransition t
  let vMap (w : V) := (T (p, w)).2
  have hv : ContDiffAt ℝ ∞ vMap 0 := by
    apply contMDiffAt_iff_contDiffAt.mp
    have hT₀ := hT.contMDiffAt (T.open_source.mem_nhds (hSource p))
    exact contMDiffAt_snd.comp 0 (hT₀.comp 0 (contMDiffAt_const.prodMk contMDiffAt_id))
  have hDer : HasFDerivAt (fun w : V => (F ((t, p), w)).2)
      ((1 - α) • ContinuousLinearMap.id ℝ V + α • fderiv ℝ vMap 0) 0 :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : V)).const_smul (1 - α)).add
      ((hv.differentiableAt (by simp)).hasFDerivAt.const_smul α)
  have hVert : Injective (mfderiv (Model V) (Model V) (fun w => (F ((t, p), w)).2) 0) := by
    let L : V →L[ℝ] V := mfderiv (Model V) (Model V) (fun w => (F ((t, p), w)).2) 0
    have hEq : L = (1 - α) • ContinuousLinearMap.id ℝ V + α • fderiv ℝ vMap 0 := by
      change (mfderiv (Model V) (Model V) (fun w => (F ((t, p), w)).2) 0 : V →L[ℝ] V) = _
      rw [mfderiv_eq_fderiv, hDer.fderiv]
      rfl
    change Injective L
    rw [hEq]
    exact hInjective p α ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let : ChartedSpace (ℝ × Euc m) (ℝ × Sphere E) :=
    inferInstanceAs (ChartedSpace (ModelProd ℝ (Euc m)) (ℝ × Sphere E))
  have hModel : Model (ℝ × Euc m) = (Model ℝ).prod (𝓡 m) := modelWithCornersSelf_prod
  let : IsManifold (Model (ℝ × Euc m)) ∞ (ℝ × Sphere E) := by
    rw [hModel]
    exact IsManifold.prod ℝ (Sphere E)
  have hSm' : ContMDiffOn ((Model (ℝ × Euc m)).prod (Model V)) ((Model (ℝ × Euc m)).prod (Model V)) ∞ F D := by
    rw [hModel]
    exact hSm
  rw [show TimeTubeModel m V = (Model (ℝ × Euc m)).prod (Model V) from by rw [hModel]]
  exact isLocalDiffeomorphAt_fixedZeroSection_of_vertical (E := ℝ × Euc m)
    F (t, p) hD hP hSm'  (Eventually.of_forall fun q => tubularChartInterpolation_fixedZeroSection T hZero q.1 q.2)
    hVert

end

end Uniruledness.AbelianCover
