import Uniruledness.AbelianCover.SmoothODEOpenDomain
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-! Jointly smooth flows near time zero on a finite-dimensional manifold. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

private def chartVelocity (p : M) (W : ∀ x : M, TangentSpace (Model E) x) (z : E) :=
  let c := chartAt E p
  let tr := trivializationAt E (TangentSpace (M := M) (Model E)) p
  tr.continuousLinearMapAt ℝ (c.symm z) (W (c.symm z))

set_option maxHeartbeats 2500000 in
omit [FiniteDimensional ℝ E] in
private theorem chartVelocity_contDiffOn (p : M) (W : ∀ x : M, TangentSpace (Model E) x)
    (hW : ContMDiff (Model E) ((Model E).prod (Model E)) ∞ (fun y => TotalSpace.mk' E y (W y))) :
    ContDiffOn ℝ ∞ (chartVelocity p W) (chartAt E p).target := by
  let : IsManifold (Model E) (∞ + 1) M := by simpa using (inferInstance : IsManifold (Model E) ∞ M)
  let c := chartAt E p
  let tr := trivializationAt E (TangentSpace (M := M) (Model E)) p
  intro z hz
  have hz' : c.symm z ∈ c.source := c.map_target hz
  have hTr := (Bundle.Trivialization.contMDiffAt_section_iff (s := W) tr hz').mp (hW (c.symm z))
  have hC : ContMDiffAt (Model E) (Model E) ∞ c.symm z :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz)
  apply ContDiffAt.contDiffWithinAt
  apply (contMDiffAt_iff_contDiffAt.mp (hTr.comp z hC)).congr_of_eventuallyEq
  filter_upwards [c.open_target.eventually_mem hz] with u hu
  exact tr.continuousLinearMapAt_apply_of_mem (R := ℝ) (c.map_target hu) _

set_option maxHeartbeats 2900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem chartVelocity_mfderiv (p : M) (W : ∀ x : M, TangentSpace (Model E) x)
    (z : E) (hz : z ∈ (chartAt E p).target) :
    let A : E →L[ℝ] E := mfderiv (Model E) (Model E) (chartAt E p).symm z
    A (chartVelocity p W z) = (W ((chartAt E p).symm z) : E) := by
  intro A
  let c := chartAt E p
  let tr := trivializationAt E (TangentSpace (M := M) (Model E)) p
  let y := c.symm z
  have hy : y ∈ c.source := c.map_target hz
  have hD : (mfderiv (Model E) (Model E) c.symm z : E →L[ℝ] E) = tr.symmL ℝ y := by
    have hT := TangentBundle.symmL_trivializationAt (I := Model E) hy
    rw [show (extChartAt (Model E) p) y = z from c.right_inv hz] at hT
    simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hT
    exact hT.symm
  change A (tr.continuousLinearMapAt ℝ y (W y)) = W y
  exact (congrArg (fun L : E →L[ℝ] E => L (tr.continuousLinearMapAt ℝ y (W y))) hD).trans
    (tr.symmL_continuousLinearMapAt hy _)

set_option maxHeartbeats 4700000 in
set_option synthInstance.maxHeartbeats 170000 in
/-- A smooth native vector field has a local flow jointly smooth in
the base point and time, and each time-slice solves the native ODE. -/
theorem exists_manifoldLocalFlow (W : ∀ x : M, TangentSpace (Model E) x)
    (hW : ContMDiff (Model E) ((Model E).prod (Model E)) ∞ (fun y => TotalSpace.mk' E y (W y))) (p : M) :
    ∃ Φ : M × ℝ → M,
      (∀ᶠ q in 𝓝 (p, (0 : ℝ)), ContMDiffAt ((Model E).prod (Model ℝ)) (Model E) ∞ Φ q) ∧
      ∀ᶠ q in 𝓝 (p, (0 : ℝ)), Φ (q.1, 0) = q.1 ∧
        HasMFDerivAt (Model ℝ) (Model E) (fun t => Φ (q.1, t)) q.2
          ((1 : ℝ →L[ℝ] ℝ).smulRight (W (Φ q))) := by
  let c := chartAt E p
  have hp : p ∈ c.source := mem_chart_source _ _
  have hx : c p ∈ c.target := c.map_source hp
  obtain ⟨φ, hφ, hODE⟩ := exists_smoothODEFlowOn_open c.open_target (chartVelocity_contDiffOn p W hW) (c p) hx
  let Q (q : M × ℝ) := (c q.1, q.2)
  let Φ := c.symm ∘ φ ∘ Q
  have hC (x : M) (hx' : x ∈ c.source) : ContMDiffAt (Model E) (Model E) ∞ c x :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hx')
  have hQ (q : M × ℝ) (hq : q.1 ∈ c.source) :
      ContMDiffAt ((Model E).prod (Model ℝ)) (Model (E × ℝ)) ∞ Q q :=
    ((hC q.1 hq).comp q contMDiffAt_fst).prodMk_space contMDiffAt_snd
  have hT : Tendsto Q (𝓝 (p, (0 : ℝ))) (𝓝 (c p, (0 : ℝ))) :=
    (hQ (p, 0) hp).continuousAt.tendsto
  have hNear : ∀ᶠ q : M × ℝ in 𝓝 (p, (0 : ℝ)), q.1 ∈ c.source :=
    continuousAt_fst.eventually (c.open_source.eventually_mem hp)
  refine ⟨Φ, ?_, ?_⟩
  · filter_upwards [hNear, hT.eventually hφ, hT.eventually hODE] with q hq hS hO
    have hI : ContMDiffAt (Model E) (Model E) ∞ c.symm (φ (Q q)) :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hO.2.1)
    exact hI.comp q (hS.contMDiffAt.comp q (hQ q hq))
  · filter_upwards [hNear, hT.eventually hODE] with q hq hO
    have hZ : φ (Q q) ∈ c.target := hO.2.1
    have hI : MDifferentiableAt (Model E) (Model E) c.symm (φ (Q q)) :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hZ
    refine ⟨?_, ?_⟩
    · change c.symm (φ (c q.1, 0)) = q.1
      rw [show φ (c q.1, 0) = c q.1 from hO.1, c.left_inv hq]
    · let γ (s : ℝ) := φ (c q.1, s)
      let D : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight (chartVelocity p W (φ (Q q)))
      have hγF : HasFDerivAt γ D q.2 := hO.2.2.hasFDerivAt
      have hγ : HasMFDerivAt (Model ℝ) (Model E) γ q.2 D :=
        hasMFDerivAt_iff_hasFDerivAt.mpr hγF
      let A : E →L[ℝ] E := mfderiv (Model E) (Model E) c.symm (φ (Q q))
      have hInv := HasMFDerivAt.comp q.2 hI.hasMFDerivAt hγ
      have hLin : A.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (chartVelocity p W (φ (Q q)))) =
          (1 : ℝ →L[ℝ] ℝ).smulRight (W (Φ q) : E) := by
        apply ContinuousLinearMap.ext
        intro s
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, map_smul]
        exact congrArg (s • ·) (chartVelocity_mfderiv p W (φ (Q q)) hZ)
      change HasMFDerivAt (Model ℝ) (Model E) (c.symm ∘ γ) q.2
        (A.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (chartVelocity p W (φ (Q q))))) at hInv
      exact hLin ▸ hInv

end

end Uniruledness.AbelianCover
