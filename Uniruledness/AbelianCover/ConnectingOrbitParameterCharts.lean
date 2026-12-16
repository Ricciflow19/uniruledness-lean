import Uniruledness.AbelianCover.ConnectingOrbitCompactParameter
import Uniruledness.AbelianCover.CompactLocalDiffeomorphNeighborhood
import Uniruledness.AbelianCover.ManifoldLocalInverse

/-! The compact orbit parameter has smooth scalar inverse
charts in the regular strip and in the radial coordinates
at the two endpoints. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev R := 𝓘(ℝ, ℝ)

private theorem scalar_local_diffeomorph_of_deriv_ne_zero
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {t : ℝ} (ht : deriv g t ≠ 0) :
    IsLocalDiffeomorphAt R R ∞ g t := by
  let L := (LinearEquiv.smulOfNeZero ℝ ℝ (deriv g t) ht).toContinuousLinearEquiv
  have hInv : (fderiv ℝ g t).IsInvertible := by
    refine ⟨L, ?_⟩
    rw [(hg.differentiable (by simp) t).hasDerivAt.hasFDerivAt.fderiv]
    apply ContinuousLinearMap.ext
    intro x
    change deriv g t * x = x * deriv g t
    exact mul_comm _ _
  apply isLocalDiffeomorphAt_of_smooth_invertible g t isOpen_univ (mem_univ _)
    hg.contMDiff.contMDiffOn
  rw [mfderiv_eq_fderiv]
  exact hInv

private theorem exists_scalar_chart_at_of_deriv_ne_zero
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {t : ℝ} (ht : deriv g t ≠ 0) :
    ∃ T : OpenPartialHomeomorph ℝ ℝ, t ∈ T.source ∧ (T : ℝ → ℝ) = g ∧
      ContDiffOn ℝ ∞ T T.source ∧ ContDiffOn ℝ ∞ T.symm T.target := by
  have hLoc : IsLocalDiffeomorphOn R R ∞ g ({t} : Set ℝ) := by
    rintro ⟨s, hs⟩
    have he : s = t := mem_singleton_iff.mp hs
    subst s
    exact scalar_local_diffeomorph_of_deriv_ne_zero hg ht
  have hInj : InjOn g ({t} : Set ℝ) := by
    intro x hx y hy _
    exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
  obtain ⟨T, hSrc, _, _, hEq, hT, hTi⟩ :=
    exists_openPartialHomeomorph_near_compact R R g isCompact_singleton isOpen_univ
      (subset_univ _) hInj hLoc
  exact ⟨T, hSrc (mem_singleton _), hEq, hT.contDiffOn, hTi.contDiffOn⟩

/-- A smooth injective scalar function with nonzero
derivative has a smooth inverse on its open domain. -/
theorem exists_smooth_scalar_chart_on_of_injOn_deriv_ne_zero
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) {U : Set ℝ} (hU : IsOpen U)
    (hInj : InjOn g U) (hDer : ∀ s ∈ U, deriv g s ≠ 0) :
    ∃ T : OpenPartialHomeomorph ℝ ℝ, T.source = U ∧ T.target = g '' U ∧
      (T : ℝ → ℝ) = g ∧ ContDiffOn ℝ ∞ T T.source ∧ ContDiffOn ℝ ∞ T.symm T.target := by
  have hLoc : IsLocalDiffeomorphOn R R ∞ g U :=
    fun s => scalar_local_diffeomorph_of_deriv_ne_zero hg (hDer s s.property)
  obtain ⟨T, hS, hT, hEq, hSm, hInv⟩ :=
    exists_openPartialHomeomorph_of_injOn_isLocalDiffeomorphOn R R hU hInj hLoc
  exact ⟨T, hS, hT, hEq, hSm.contDiffOn, hInv.contDiffOn⟩

/-- Local scalar inverse charts for the two radial
coordinates at the endpoints of the compact parameter. -/
theorem exists_connectingOrbit_radial_parameter_charts {a b : ℝ} (hab : a < b) :
    ∃ (T₀ T₁ : OpenPartialHomeomorph ℝ ℝ),
      0 ∈ T₀.source ∧ 1 ∈ T₁.source ∧
      (T₀ : ℝ → ℝ) = connectingOrbitInitialRadius a b ∧
      (T₁ : ℝ → ℝ) = connectingOrbitTerminalRadius a b ∧
      ContDiffOn ℝ ∞ T₀ T₀.source ∧ ContDiffOn ℝ ∞ T₀.symm T₀.target ∧
      ContDiffOn ℝ ∞ T₁ T₁.source ∧ ContDiffOn ℝ ∞ T₁.symm T₁.target := by
  have hD₀ := (hasDerivAt_connectingOrbitInitialRadius_zero a b).deriv
  have hD₁ := (hasDerivAt_connectingOrbitTerminalRadius_one a b).deriv
  have hs := (Real.sqrt_pos.2 (sub_pos.mpr hab)).ne'
  obtain ⟨T₀, h₀, he₀, hT₀, hTi₀⟩ := exists_scalar_chart_at_of_deriv_ne_zero
    (contDiff_connectingOrbitInitialRadius a b) (hD₀.symm ▸ hs)
  obtain ⟨T₁, h₁, he₁, hT₁, hTi₁⟩ := exists_scalar_chart_at_of_deriv_ne_zero
    (contDiff_connectingOrbitTerminalRadius a b) (hD₁.symm ▸ neg_ne_zero.mpr hs)
  exact ⟨T₀, T₁, h₀, h₁, he₀, he₁, hT₀, hTi₀, hT₁, hTi₁⟩

/-- The compact orbit parameter's height has a smooth
inverse over the whole regular interval. -/
theorem exists_connectingOrbit_regular_parameter_chart {a b : ℝ} (hab : a < b) :
    ∃ T : OpenPartialHomeomorph ℝ ℝ,
      T.source = Ioo 0 1 ∧ T.target = Ioo a b ∧ (T : ℝ → ℝ) = connectingOrbitCompactHeight a b ∧
      ContDiffOn ℝ ∞ T T.source ∧ ContDiffOn ℝ ∞ T.symm T.target := by
  let g := connectingOrbitCompactHeight a b
  have hg := contDiff_connectingOrbitCompactHeight hab.le
  have hInj : InjOn g (Ioo 0 1) :=
    (strictMonoOn_connectingOrbitCompactHeight hab).injOn.mono Ioo_subset_Icc_self
  have hLoc : IsLocalDiffeomorphOn R R ∞ g (Ioo 0 1) := by
    intro s
    exact scalar_local_diffeomorph_of_deriv_ne_zero hg
      (deriv_connectingOrbitCompactHeight_pos hab s.property).ne'
  obtain ⟨T, hS, hT, hEq, hSm, hInv⟩ :=
    exists_openPartialHomeomorph_of_injOn_isLocalDiffeomorphOn R R isOpen_Ioo hInj hLoc
  have hImage : g '' Ioo 0 1 = Ioo a b := by
    ext r
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact connectingOrbitCompactHeight_between hab ht
    · intro hr
      have hTarget : r ∈ Icc (g 0) (g 1) := by
        change r ∈ Icc (connectingOrbitCompactHeight a b 0) (connectingOrbitCompactHeight a b 1)
        rw [connectingOrbitCompactHeight_zero, connectingOrbitCompactHeight_one]
        exact Ioo_subset_Icc_self hr
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
        hg.continuous.continuousOn hTarget
      have h₀ : t ≠ 0 := fun h =>
        hr.1.ne (((congrArg g h).trans (connectingOrbitCompactHeight_zero a b)).symm.trans he)
      have h₁ : t ≠ 1 := fun h =>
        hr.2.ne (he.symm.trans ((congrArg g h).trans (connectingOrbitCompactHeight_one a b)))
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 h₀.symm, lt_of_le_of_ne ht.2 h₁⟩, he⟩
  exact ⟨T, hS, hT.trans hImage, hEq, hSm.contDiffOn, hInv.contDiffOn⟩

end

end Uniruledness.AbelianCover
