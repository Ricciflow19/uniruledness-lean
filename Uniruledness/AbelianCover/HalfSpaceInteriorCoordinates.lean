import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Smooth coordinates from Euclidean space onto the open half-space. -/

namespace Uniruledness.AbelianCover

open Function Set Topology WithLp
open scoped ContDiff Manifold

noncomputable section

variable (d : ℕ) [NeZero d]

private abbrev Euc := EuclideanSpace ℝ (Fin d)

private def mapFirstCoordinate (f : ℝ → ℝ) (x : Euc d) : Euc d :=
  toLp 2 (update (fun i => x i) 0 (f (x 0)))

@[simp] private theorem mapFirstCoordinate_zero (f : ℝ → ℝ) (x : Euc d) :
    mapFirstCoordinate d f x 0 = f (x 0) := by simp [mapFirstCoordinate]

private theorem mapFirstCoordinate_other (f : ℝ → ℝ) (x : Euc d) {i : Fin d} (hi : i ≠ 0) :
    mapFirstCoordinate d f x i = x i := by simp [mapFirstCoordinate, hi]

private theorem contDiffOn_mapFirstCoordinate {f : ℝ → ℝ} {s : Set ℝ} {n : ℕ∞ω}
    (hf : ContDiffOn ℝ n f s) :
    ContDiffOn ℝ n (mapFirstCoordinate d f) {x | x 0 ∈ s} := by
  apply contDiffOn_piLp' 2
  intro i
  by_cases hi : i = 0
  · subst i
    have hEval : ContDiffOn ℝ n (fun x : Euc d => x 0) {x | x 0 ∈ s} :=
      contDiffOn_piLp_apply 2
    change ContDiffOn ℝ n (fun x : Euc d => mapFirstCoordinate d f x 0) {x | x 0 ∈ s}
    simpa only [mapFirstCoordinate_zero] using (show ContDiffOn ℝ n (fun x : Euc d => f (x 0)) {x | x 0 ∈ s} from
      hf.comp hEval (fun _ hx => hx))
  · simpa only [mapFirstCoordinate_other d f _ hi] using
      (contDiffOn_piLp_apply (p := 2) (i := i) :
        ContDiffOn ℝ n (fun x : Euc d => x i) {x | x 0 ∈ s})

private theorem smooth_expFirst : ContDiff ℝ ∞ (mapFirstCoordinate d Real.exp) := by
  rw [← contDiffOn_univ]
  have h := contDiffOn_mapFirstCoordinate d Real.contDiff_exp.contDiffOn (s := univ) (n := ∞)
  simpa using h

private theorem smooth_logFirst :
    ContDiffOn ℝ ∞ (mapFirstCoordinate d Real.log) {x | 0 < x 0} := by
  apply contDiffOn_mapFirstCoordinate d (s := Ioi 0)
  intro r hr
  exact (Real.contDiffAt_log.mpr (ne_of_gt hr)).contDiffWithinAt

/-- Exponentiating the first coordinate is a chart onto the interior
of the standard half-space. -/
def expFirstOpenPartialHomeomorph : OpenPartialHomeomorph (Euc d) (EuclideanHalfSpace d) where
  toFun x := ⟨mapFirstCoordinate d Real.exp x, by simpa using (Real.exp_pos (x 0)).le⟩
  invFun y := mapFirstCoordinate d Real.log y.1
  source := univ
  target := {y | 0 < y.1 0}
  map_source' x _ := by change 0 < mapFirstCoordinate d Real.exp x 0; simpa using Real.exp_pos (x 0)
  map_target' _ _ := mem_univ _
  left_inv' x _ := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp
    · rw [mapFirstCoordinate_other d _ _ hi, mapFirstCoordinate_other d _ _ hi]
  right_inv' y hy := by
    apply Subtype.ext
    ext i
    by_cases hi : i = 0
    · subst i
      simp only [mapFirstCoordinate_zero]
      exact Real.exp_log hy
    · rw [mapFirstCoordinate_other d _ _ hi, mapFirstCoordinate_other d _ _ hi]
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ _ |>.comp continuous_subtype_val)
  continuousOn_toFun := ((smooth_expFirst d).continuous.subtype_mk
    (fun x => by simpa using (Real.exp_pos (x 0)).le)).continuousOn
  continuousOn_invFun := (smooth_logFirst d).continuousOn.comp continuous_subtype_val.continuousOn
    (fun _ hx => hx)

/-- The Euclidean chart onto the interior of the half-space has
a smooth inverse on its open target. -/
def expFirstPartialDiffeomorph :
    PartialDiffeomorph 𝓘(ℝ, Euc d) (𝓡∂ d) (Euc d) (EuclideanHalfSpace d) ∞ := by
  let e := expFirstOpenPartialHomeomorph d
  refine
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := ?_
      contMDiffOn_invFun := ?_ }
  · have he : (𝓡∂ d).symm ∘ mapFirstCoordinate d Real.exp = e := by
      funext x
      exact (𝓡∂ d).left_inv (e x)
    change ContMDiffOn 𝓘(ℝ, Euc d) (𝓡∂ d) ∞ e e.source
    rw [← he]
    exact (𝓡∂ d).contMDiffOn_symm.comp (smooth_expFirst d).contDiffOn.contMDiffOn
      (fun x _ => mem_range_self (e x))
  · exact (smooth_logFirst d).contMDiffOn.comp (𝓡∂ d).contMDiff.contMDiffOn
      (fun _ hx => hx)

end

end Uniruledness.AbelianCover
