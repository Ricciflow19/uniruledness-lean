import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.UnitInterval

/-! A continuous cube map into a higher-dimensional vector space
can be approximated uniformly by a map missing the origin. -/

namespace Uniruledness.AbelianCover

open Function MeasureTheory Metric Set
open scoped ContDiff unitInterval

noncomputable section

private abbrev V (d : ℕ) := Fin d → ℝ

/-- A smooth map from a lower-dimensional coordinate space
has a null image in higher-dimensional coordinates. -/
theorem volume_range_eq_zero_of_contDiff_fin_lt {m n : ℕ} (hmn : m < n)
    {f : V m → V n} (hf : ContDiff ℝ 1 f) :
    volume (range f) = 0 := by
  let π : V n →L[ℝ] V m := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (Fin.castLE hmn.le i)
  have hπ : Surjective π := by
    intro y
    refine ⟨fun i => if h : i.val < m then y ⟨i.val, h⟩ else 0, ?_⟩
    ext i
    change (if h : (Fin.castLE hmn.le i).val < m then y ⟨i.val, h⟩ else 0) = y i
    simp
  let g := f ∘ π
  let D (x : V n) := (fderiv ℝ f (π x)).comp π
  have hg : range g = range f := by
    rw [show g = f ∘ π from rfl, range_comp, hπ.range_eq, image_univ]
  rw [← hg, ← image_univ]
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun x _ => (((hf.differentiable_one (π x)).hasFDerivAt).comp x π.hasFDerivAt).hasFDerivWithinAt)
  intro x _
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
  intro hk
  have hInjective : Injective (D x).toLinearMap := LinearMap.ker_eq_bot.mp hk
  have hπInj : Injective π := fun a b hab => hInjective (congrArg (fderiv ℝ f (π x)) hab)
  have hRank := LinearMap.finrank_le_finrank_of_injective (f := π.toLinearMap) hπInj
  simpa using (not_le_of_gt hmn (by simpa using hRank))

/-- Clamp each real coordinate to the closed unit interval. -/
def unitCubeClamp {m : ℕ} (x : V m) : Fin m → I :=
  fun i => ⟨max 0 (min 1 (x i)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_unitCubeClamp {m : ℕ} : Continuous (unitCubeClamp (m := m)) := by
  apply continuous_pi
  intro i
  exact (continuous_const.max (continuous_const.min (continuous_apply i))).subtype_mk _

@[simp]
theorem unitCubeClamp_coe {m : ℕ} (x : Fin m → I) :
    unitCubeClamp (fun i => (x i).val) = x := by
  funext i
  apply Subtype.ext
  change max 0 (min 1 (x i).val) = (x i).val
  rw [min_eq_right (x i).property.2, max_eq_right (x i).property.1]

/-- Uniformly approximate a continuous cube map by a map
avoiding zero, when the target has strictly more coordinates. -/
theorem exists_cube_map_close_avoiding_zero {m n : ℕ} (hmn : m < n)
    (f : C(Fin m → I, V n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(Fin m → I, V n), (∀ x, ‖g x - f x‖ < ε) ∧ ∀ x, g x ≠ 0 := by
  let e : V m → V n := f ∘ unitCubeClamp
  have he : Continuous e := f.continuous.comp continuous_unitCubeClamp
  obtain ⟨q, hq, hClose, _⟩ := he.exists_contDiff_approx 1
    (ε := fun _ => ε / 2) continuous_const (fun _ => by positivity)
  have hZero := volume_range_eq_zero_of_contDiff_fin_lt hmn hq
  obtain ⟨a, ha, ha'⟩ : ∃ a ∈ ball (0 : V n) (ε / 2), a ∉ range q := by
    by_contra! h
    have hPos : 0 < volume (ball (0 : V n) (ε / 2)) :=
      isOpen_ball.measure_pos volume ⟨0, mem_ball_self (by positivity)⟩
    exact hPos.not_ge (hZero ▸ measure_mono h)
  let v (x : Fin m → I) : V m := fun i => (x i).val
  have hv : Continuous v := continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  refine ⟨⟨fun x => q (v x) - a, (hq.continuous.comp hv).sub continuous_const⟩, ?_, ?_⟩
  · intro x
    have hx := hClose (v x)
    change dist (q (v x)) (f (unitCubeClamp (v x))) < ε / 2 at hx
    rw [unitCubeClamp_coe, dist_eq_norm] at hx
    have haN := mem_ball_zero_iff.mp ha
    change ‖q (v x) - a - f x‖ < ε
    rw [sub_right_comm]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  · intro x hx
    exact ha' ⟨v x, sub_eq_zero.mp hx⟩

end

end Uniruledness.AbelianCover
