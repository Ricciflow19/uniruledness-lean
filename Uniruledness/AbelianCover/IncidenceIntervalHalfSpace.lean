import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The two ordinary half-space charts of an interval times real three-space
-/

namespace Uniruledness.AbelianCover

open Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev T := ↥(Set.Icc (0 : ℝ) 1)
private abbrev U := Fin 3 → ℝ
private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev H := EuclideanHalfSpace 4

/-- The linear identification placing the interpolation parameter in the first Euclidean coordinate. -/
def incidenceParameterLinearEquiv : (ℝ × U) ≃L[ℝ] E :=
  (show (ℝ × U) ≃ₗ[ℝ] E from
    { toFun := fun x => WithLp.toLp 2 (Fin.cons x.1 x.2)
      invFun := fun x => (x 0, fun j => x j.succ)
      left_inv := fun x => Prod.ext rfl (funext fun _ => rfl)
      right_inv := fun x => by
        ext j
        refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
      map_add' := fun x y => by
        ext j
        refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
      map_smul' := fun a x => by
        ext j
        refine Fin.cases ?_ (fun _ => ?_) j <;> rfl }).toContinuousLinearEquiv

@[simp] theorem incidenceParameterLinearEquiv_first (x : ℝ × U) : incidenceParameterLinearEquiv x 0 = x.1 := rfl
@[simp] theorem incidenceParameterLinearEquiv_other (x : ℝ × U) (j : Fin 3) : incidenceParameterLinearEquiv x j.succ = x.2 j := rfl
@[simp] theorem incidenceParameterLinearEquiv_symm_first (x : E) : (incidenceParameterLinearEquiv.symm x).1 = x 0 := rfl

/-- The lower endpoint uses the parameter itself; the upper endpoint uses its complement. -/
def incidenceParameterFlip (upper : Bool) (t : ℝ) : ℝ := if upper then 1 - t else t

@[simp] theorem incidenceParameterFlip_involutive (upper : Bool) (t : ℝ) :
    incidenceParameterFlip upper (incidenceParameterFlip upper t) = t := by
  cases upper <;> simp [incidenceParameterFlip]

theorem incidenceParameterFlip_mem (upper : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    incidenceParameterFlip upper t ∈ Icc (0 : ℝ) 1 := by
  cases upper
  · simpa [incidenceParameterFlip] using ht
  · change 0 ≤ 1 - t ∧ 1 - t ≤ 1
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem incidenceParameterFlip_contDiff (upper : Bool) : ContDiff ℝ ∞ (incidenceParameterFlip upper) := by
  cases upper
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

/-- The smooth affine ambient coordinate transformation used by a lower or upper interval chart. -/
def incidenceHalfSpaceAmbient (upper : Bool) (x : ℝ × U) : E :=
  incidenceParameterLinearEquiv (incidenceParameterFlip upper x.1, x.2)

/-- Its inverse affine coordinate transformation on the full Euclidean model. -/
def incidenceHalfSpaceAmbientInv (upper : Bool) (v : E) : ℝ × U :=
  (incidenceParameterFlip upper (incidenceParameterLinearEquiv.symm v).1, (incidenceParameterLinearEquiv.symm v).2)

theorem incidenceHalfSpaceAmbient_contDiff (upper : Bool) : ContDiff ℝ ∞ (incidenceHalfSpaceAmbient upper) :=
  incidenceParameterLinearEquiv.contDiff.comp (((incidenceParameterFlip_contDiff upper).comp contDiff_fst).prodMk contDiff_snd)

theorem incidenceHalfSpaceAmbientInv_contDiff (upper : Bool) : ContDiff ℝ ∞ (incidenceHalfSpaceAmbientInv upper) :=
  (((incidenceParameterFlip_contDiff upper).comp contDiff_fst).prodMk contDiff_snd).comp incidenceParameterLinearEquiv.symm.contDiff

private def intervalHalfSpaceForward (upper : Bool) (x : T × U) : H :=
  ⟨incidenceHalfSpaceAmbient upper (x.1.val, x.2), (incidenceParameterFlip_mem upper x.1.property).1⟩

private def intervalHalfSpaceInverse (upper : Bool) (y : H) : T × U :=
  let v := incidenceParameterLinearEquiv.symm y.val
  (⟨incidenceParameterFlip upper (min 1 v.1),
    incidenceParameterFlip_mem upper ⟨le_min zero_le_one (by exact y.property), min_le_left _ _⟩⟩, v.2)

/-- The ordinary lower or upper half-space chart of the interval product. -/
def incidenceIntervalHalfSpaceChart (upper : Bool) : OpenPartialHomeomorph (T × U) H := by
  let f := intervalHalfSpaceForward upper
  let g := intervalHalfSpaceInverse upper
  let S : Set (T × U) := {p | incidenceParameterFlip upper p.1.val < 1}
  let W : Set H := {q | q.val 0 < 1}
  have hf : Continuous f := ((incidenceHalfSpaceAmbient_contDiff upper).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  have hg₁ : Continuous fun y : H => incidenceParameterFlip upper (min 1 ((incidenceParameterLinearEquiv.symm y.val).1)) :=
    (incidenceParameterFlip_contDiff upper).continuous.comp
      (continuous_const.min (continuous_fst.comp (incidenceParameterLinearEquiv.symm.continuous.comp continuous_subtype_val)))
  have hg₂ : Continuous fun y : H => (incidenceParameterLinearEquiv.symm y.val).2 :=
    continuous_snd.comp (incidenceParameterLinearEquiv.symm.continuous.comp continuous_subtype_val)
  have hCoord : Continuous (fun y : H => y.val 0) :=
    continuous_fst.comp (incidenceParameterLinearEquiv.symm.continuous.comp continuous_subtype_val)
  refine
    { toFun := f
      invFun := g
      source := S
      target := W
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := isOpen_lt ((incidenceParameterFlip_contDiff upper).continuous.comp
        (continuous_subtype_val.comp continuous_fst)) continuous_const
      open_target := isOpen_lt hCoord continuous_const
      continuousOn_toFun := hf.continuousOn
      continuousOn_invFun := ((hg₁.subtype_mk _).prodMk hg₂).continuousOn }
  · intro p hp
    exact hp
  · intro y hy
    change incidenceParameterFlip upper (incidenceParameterFlip upper (min 1 (incidenceParameterLinearEquiv.symm y.val).1)) < 1
    rw [incidenceParameterFlip_involutive, incidenceParameterLinearEquiv_symm_first, min_eq_right (show y.val 0 ≤ 1 from hy.le)]
    exact hy
  · intro x hx
    apply Prod.ext
    · apply Subtype.ext
      change incidenceParameterFlip upper (min 1 (incidenceParameterLinearEquiv.symm
        (incidenceParameterLinearEquiv (incidenceParameterFlip upper x.1.val, x.2))).1) = x.1.val
      rw [incidenceParameterLinearEquiv.symm_apply_apply,
        min_eq_right (incidenceParameterFlip_mem upper x.1.property).2, incidenceParameterFlip_involutive]
    · change (incidenceParameterLinearEquiv.symm
        (incidenceParameterLinearEquiv (incidenceParameterFlip upper x.1.val, x.2))).2 = x.2
      rw [incidenceParameterLinearEquiv.symm_apply_apply]
  · intro y hy
    apply Subtype.ext
    change incidenceParameterLinearEquiv (incidenceParameterFlip upper (incidenceParameterFlip upper (min 1 (incidenceParameterLinearEquiv.symm y.val).1)),
      (incidenceParameterLinearEquiv.symm y.val).2) = y.val
    have hLE : (incidenceParameterLinearEquiv.symm y.val).1 ≤ 1 := hy.le
    rw [incidenceParameterFlip_involutive, min_eq_right hLE]
    exact incidenceParameterLinearEquiv.apply_symm_apply _

@[simp] theorem incidenceIntervalHalfSpaceChart_source (upper : Bool) :
    (incidenceIntervalHalfSpaceChart upper).source = {p | incidenceParameterFlip upper p.1.val < 1} := rfl

@[simp] theorem incidenceIntervalHalfSpaceChart_target (upper : Bool) :
    (incidenceIntervalHalfSpaceChart upper).target = {q | q.val 0 < 1} := rfl

/-- Reading the chart as Euclidean coordinates gives the affine map without clamping on its source. -/
theorem incidenceIntervalHalfSpaceChart_model_apply (upper : Bool) (p : T × U) :
    (𝓡∂ 4) (incidenceIntervalHalfSpaceChart upper p) = incidenceHalfSpaceAmbient upper (p.1.val, p.2) := rfl

/-- On the chart's target the original interval coordinate is read by the inverse affine map. -/
theorem incidenceIntervalHalfSpaceChart_inverse_ambient (upper : Bool) (y : H)
    (hy : y ∈ (incidenceIntervalHalfSpaceChart upper).target) :
    (((incidenceIntervalHalfSpaceChart upper).symm y).1.val,
      ((incidenceIntervalHalfSpaceChart upper).symm y).2) = incidenceHalfSpaceAmbientInv upper y.val := by
  change y.val 0 < 1 at hy
  change (incidenceParameterFlip upper (min 1 (incidenceParameterLinearEquiv.symm y.val).1),
    (incidenceParameterLinearEquiv.symm y.val).2) = _
  rw [min_eq_right (show (incidenceParameterLinearEquiv.symm y.val).1 ≤ 1 from hy.le)]
  rfl

end

end Uniruledness.AbelianCover
