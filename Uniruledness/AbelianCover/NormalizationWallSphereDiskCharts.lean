import Uniruledness.AbelianCover.NormalizationExceptionalWallDiscs
import Uniruledness.AbelianCover.ToricExceptionalWallSpinObstruction

/-! The two closed discs parameterize the compactified complex plane
and agree along their identified equator before mapping into the
normalization. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology unitInterval
open scoped OnePoint

noncomputable section

private abbrev D := closedBall (0 : ℂ) 1
private abbrev S := sphere (0 : ℂ) 1

private def complexInverseChart (z : ℂ) : OnePoint ℂ := if z = 0 then ∞ else (z⁻¹ : ℂ)

private theorem complexInverseChart_continuous : Continuous complexInverseChart := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    change Tendsto complexInverseChart (𝓝 0) (𝓝 (complexInverseChart 0))
    rw [show complexInverseChart 0 = ∞ from ite_eq_left rfl]
    apply OnePoint.le_nhds_infty.mpr
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    let s := max 0 R + 1
    have hs : 0 < s := by dsimp [s]; positivity
    have hNear : ball (0 : ℂ) s⁻¹ ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (inv_pos.mpr hs)
    change ∀ᶠ w in 𝓝 (0 : ℂ), complexInverseChart w ∈ (↑) '' Kᶜ ∪ {∞}
    filter_upwards [hNear] with w hw
    by_cases hw₀ : w = 0
    · exact Or.inr (mem_singleton_iff.mpr (ite_eq_left hw₀))
    · rw [complexInverseChart, ite_eq_right hw₀]
      left
      refine ⟨w⁻¹, ?_, rfl⟩
      intro h
      have hUpper : ‖w⁻¹‖ ≤ R := by simpa using hR h
      have hwNorm : ‖w‖ < s⁻¹ := by simpa using hw
      have hLower : s < ‖w⁻¹‖ := by
        rw [norm_inv]
        exact (lt_inv_comm₀ hs (norm_pos_iff.mpr hw₀)).mpr hwNorm
      have hRs : R ≤ s := (le_max_right 0 R).trans (by dsimp [s]; linarith)
      exact (not_lt_of_ge (hUpper.trans hRs)) hLower
  · have hAt : ContinuousAt (fun w : ℂ => ((w⁻¹ : ℂ) : OnePoint ℂ)) z :=
      OnePoint.continuous_coe.continuousAt.comp (continuousAt_id.inv₀ hz)
    apply hAt.congr_of_eventuallyEq
    filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ ({0}ᶜ : Set ℂ) from hz)] with w hw
    exact ite_eq_right hw

/-- The full inverse affine chart of the compactified complex plane. -/
def complexSphereInverseAffineChart : C(ℂ, OnePoint ℂ) :=
  ⟨complexInverseChart, complexInverseChart_continuous⟩

@[simp] theorem complexSphereInverseAffineChart_apply (z : ℂ) :
    complexSphereInverseAffineChart z = if z = 0 then ∞ else (z⁻¹ : ℂ) := rfl

/-- The affine chart at infinity never takes the value of the origin
of the other affine chart. -/
theorem complexSphereInverseAffineChart_ne_origin (z : ℂ) :
    complexSphereInverseAffineChart z ≠ ((0 : ℂ) : OnePoint ℂ) := by
  rw [complexSphereInverseAffineChart_apply]
  split_ifs with hz
  · exact (OnePoint.coe_ne_infty _).symm
  · intro h
    exact inv_ne_zero hz (OnePoint.coe_injective h)

/-- The two compactified affine charts restricted to their unit discs. -/
def wallSphereDiskChart (e : Fin 2) : C(D, OnePoint ℂ) :=
  if e = 0 then ⟨fun z => (z.val : OnePoint ℂ), OnePoint.continuous_coe.comp continuous_subtype_val⟩
  else ⟨fun z => complexInverseChart z.val, complexInverseChart_continuous.comp continuous_subtype_val⟩

/-- Each disc chart followed by the actual sphere map is the
corresponding exceptional-wall affine parametrization. -/
theorem normalizationExceptionalWallSphere_diskChart (e : Fin 2) (z : D) :
    normalizationExceptionalWallSphere (wallSphereDiskChart e z) = normalizationExceptionalWallAffineLift e z.val := by
  fin_cases e
  · exact normalizationExceptionalWallSphere_coe z.val
  · change normalizationExceptionalWallSphere (complexInverseChart z.val) = _
    by_cases hz : z.val = 0
    · rw [complexInverseChart, ite_eq_left hz, hz, normalizationExceptionalWallSphere_infty]
      rfl
    · rw [complexInverseChart, ite_eq_right hz, normalizationExceptionalWallSphere_coe,
        normalizationExceptionalWallAffineLift_inv _ (inv_ne_zero hz), inv_inv]
      rfl

/-- The right equator is identified with the left equator by inversion. -/
theorem wallSphereDiskChart_equator (z : S) :
    wallSphereDiskChart 1 (exceptionalWallRightBoundary z) =
      wallSphereDiskChart 0 (exceptionalWallLeftBoundary z) := by
  change complexInverseChart z.val⁻¹ = (z.val : OnePoint ℂ)
  rw [complexInverseChart, ite_eq_right (inv_ne_zero (exceptionalWallBoundary_ne_zero z)), inv_inv]

private def wallBoundaryChart (e : Fin 2) : C(S, D) :=
  if e = 0 then exceptionalWallLeftBoundary else exceptionalWallRightBoundary

/-- One traversal of the equator in either disc chart, based at the
positive real direction. -/
def wallDiskEquatorLoop (e : Fin 2) :
    Path (wallBoundaryChart e (exceptionalWallUnitCirclePath 0))
      (wallBoundaryChart e (exceptionalWallUnitCirclePath 0)) where
  toFun t := wallBoundaryChart e (exceptionalWallUnitCirclePath t.val)
  continuous_toFun := (wallBoundaryChart e).continuous.comp
    (exceptionalWallUnitCirclePath.continuous.comp continuous_subtype_val)
  source' := rfl
  target' := by
    apply congrArg (wallBoundaryChart e)
    change exceptionalWallUnitCirclePath (1 : ℝ) = exceptionalWallUnitCirclePath 0
    simpa only [zero_add] using exceptionalWallUnitCirclePath_periodic 0

@[simp] theorem wallDiskEquatorLoop_left_apply (t : I) :
    wallDiskEquatorLoop 0 t = exceptionalWallLeftBoundary (exceptionalWallUnitCirclePath t.val) := rfl

@[simp] theorem wallDiskEquatorLoop_right_apply (t : I) :
    wallDiskEquatorLoop 1 t = exceptionalWallRightBoundary (exceptionalWallUnitCirclePath t.val) := rfl

end

end Uniruledness.AbelianCover
