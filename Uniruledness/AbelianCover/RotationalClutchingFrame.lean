import Uniruledness.AbelianCover.EuclideanSpinCover
import Uniruledness.AbelianCover.EuclideanSpinPathConnected
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Order.ProjIcc

/-! A continuous frame along an interval closes up on the circle if
its endpoint change is an orientation-preserving orthogonal map. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped unitInterval

noncomputable section

variable {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev SpinAlgebra (D : Type*) [NormedAddCommGroup D] [InnerProductSpace ℝ D] :=
  CliffordAlgebra (negativeInnerProductForm D)

local instance : NormedAddCommGroup (SpinAlgebra D) := euclideanCliffordNormedGroup D
local instance : NormedSpace ℝ (SpinAlgebra D) := euclideanCliffordNormedSpace D

/-- The orientation-preserving orthogonal operators form a
path-connected space in Euclidean dimension at least two. -/
theorem euclideanRotation_pathConnectedSpace (hD : 1 < Module.rank ℝ D)
    (u : sphere (0 : D) 1) : PathConnectedSpace (EuclideanRotationSpace D) := by
  letI := euclideanSpin_pathConnectedSpace hD u
  exact euclideanSpinProjection_surjective.pathConnectedSpace euclideanSpinProjection_continuous

/-- Correct rotational endpoint mismatch without changing any of
the ranges of the isometries. -/
theorem exists_periodic_interval_frame_of_rotation (hD : 1 < Module.rank ℝ D)
    (u : sphere (0 : D) 1) (b : C(I, D →L[ℝ] E)) (hb : ∀ t, Isometry (b t))
    (R : EuclideanRotationSpace D) (hR : (b 1).comp R.val = b 0) :
    ∃ B : C(I, D →L[ℝ] E), B 0 = b 0 ∧ B 1 = b 0 ∧
      (∀ t, Isometry (B t)) ∧ ∀ t, (B t).toLinearMap.range = (b t).toLinearMap.range := by
  letI := euclideanRotation_pathConnectedSpace hD u
  let e : EuclideanRotationSpace D :=
    ⟨ContinuousLinearMap.id ℝ D, isometry_id, LinearMap.det_id⟩
  let γ := PathConnectedSpace.somePath e R
  let h : C(I, D →L[ℝ] D) := ⟨fun t => (γ t).val, continuous_subtype_val.comp γ.continuous⟩
  let B : C(I, D →L[ℝ] E) := ⟨fun t => (b t).comp (h t), b.continuous.clm_comp h.continuous⟩
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · change (b 0).comp (γ 0).val = b 0
    rw [γ.source]
    exact ContinuousLinearMap.comp_id _
  · change (b 1).comp (γ 1).val = b 0
    rwa [γ.target]
  · intro t
    exact (hb t).comp (γ t).property.1
  · intro t
    have hu : Surjective ((γ t).val.toLinearMap) :=
      LinearMap.surjective_of_injective (γ t).property.1.injective
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hu)

/-- The interval parametrization of the additive circle of period one. -/
def unitIntervalCircle : C(I, AddCircle (1 : ℝ)) :=
  ⟨fun t => (t.val : AddCircle (1 : ℝ)), (AddCircle.continuous_mk' _).comp continuous_subtype_val⟩

theorem unitIntervalCircle_surjective : Surjective unitIntervalCircle := by
  intro a
  let t : I := ⟨AddCircle.equivIco (1 : ℝ) 0 a, by
    have h := (AddCircle.equivIco (1 : ℝ) 0 a).property
    exact ⟨h.1, h.2.le.trans_eq (by simp)⟩⟩
  exact ⟨t, (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply a⟩

/-- A continuous map on the interval with equal endpoint values
descends to the period-one circle. -/
theorem exists_circle_map_of_periodic_interval {M : Type*} [TopologicalSpace M]
    (f : C(I, M)) (h : f 0 = f 1) :
    ∃ g : C(AddCircle (1 : ℝ), M), g.comp unitIntervalCircle = f := by
  let cut : ℝ → I := Set.projIcc 0 1 zero_le_one
  let F := f ∘ cut
  have hF : Continuous F := f.continuous.comp (continuous_projIcc (h := zero_le_one))
  have hEq : F 0 = F 1 := by
    change f (cut 0) = f (cut 1)
    rw [show cut 0 = 0 from projIcc_left _, show cut 1 = 1 from projIcc_right _, h]
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let g := AddCircle.liftIco (1 : ℝ) 0 F
  have hg : Continuous g := AddCircle.liftIco_zero_continuous hEq hF.continuousOn
  refine ⟨⟨g, hg⟩, ContinuousMap.ext ?_⟩
  intro t
  change g (t.val : AddCircle (1 : ℝ)) = f t
  have ht (y : I) (hy : y.val < 1) : g (y.val : AddCircle (1 : ℝ)) = f y := calc
    _ = F y.val := AddCircle.liftIco_zero_coe_apply ⟨y.property.1, hy⟩
    _ = f y := congrArg f (projIcc_val _ y)
  by_cases he : t.val < 1
  · exact ht t he
  · have hOne : t = 1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt he))
    subst t
    change g ((1 : ℝ) : AddCircle (1 : ℝ)) = f 1
    rw [show ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) by simp]
    exact (ht 0 zero_lt_one).trans h

/-- A frame over the interval with rotational endpoint mismatch
induces a frame over the circle with those same ranges. -/
theorem exists_circle_frame_of_rotational_clutching (hD : 1 < Module.rank ℝ D)
    (u : sphere (0 : D) 1) (b : C(I, D →L[ℝ] E)) (hb : ∀ t, Isometry (b t))
    (R : EuclideanRotationSpace D) (hR : (b 1).comp R.val = b 0) :
    ∃ B : C(AddCircle (1 : ℝ), D →L[ℝ] E),
      (∀ p, Isometry (B p)) ∧ ∀ t, (B (unitIntervalCircle t)).toLinearMap.range = (b t).toLinearMap.range := by
  obtain ⟨B, h₀, h₁, hIso, hRange⟩ := exists_periodic_interval_frame_of_rotation hD u b hb R hR
  obtain ⟨g, hg⟩ := exists_circle_map_of_periodic_interval B (h₀.trans h₁.symm)
  have h (t : I) : g (unitIntervalCircle t) = B t := DFunLike.congr_fun hg t
  refine ⟨g, ?_, fun t => (congrArg (fun T : D →L[ℝ] E => T.toLinearMap.range) (h t)).trans (hRange t)⟩
  intro p
  obtain ⟨t, rfl⟩ := unitIntervalCircle_surjective p
  exact h t ▸ hIso t

end

end Uniruledness.AbelianCover
