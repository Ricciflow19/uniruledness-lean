import Uniruledness.AbelianCover.SurgeryCylinderCoordinates
import Uniruledness.AbelianCover.LinearBasisChartMetricChange
import Uniruledness.AbelianCover.SurgeryBaseCollarNaturality
import Uniruledness.AbelianCover.CoordinateGeodesicSliceNaturality

/-! The round-ended profile collars agree under changes of sphere charts. -/

namespace Uniruledness.AbelianCover

open Matrix Metric Set
open scoped ContDiff Manifold

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {k : ℕ} [Fact (Module.finrank ℝ F = k + 1)]

private abbrev Sphere (F : Type*) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Round (k : ℕ) := conformalCoordinateMetric (I := Fin k) roundStereographicScale

/-- The rescaled stereographic matrices of the round sphere transform
by the actual chart transition on every overlap. -/
theorem surgeryCylinderSphereChart_round_pullback (p q : Sphere F) (x : Fin k → ℝ)
    (hx : x ∈ (surgeryCylinderSphereChart p).target)
    (hy : (surgeryCylinderSphereChart (k := k) p).symm x ∈ (surgeryCylinderSphereChart (k := k) q).source) :
    coordinateMetricPullback (Round k)
      (surgeryCylinderSphereChart (k := k) q ∘ (surgeryCylinderSphereChart (k := k) p).symm) x = Round k x := by
  let B := unitSphereRoundCoordinateBasis k
  have hx' : B x ∈ (chartAt (EuclideanSpace ℝ (Fin k)) p).target := by
    simpa only [surgeryCylinderSphereChart, realLinearModelChart_target, mem_preimage,
      ContinuousLinearEquiv.symm_symm] using hx
  have hy' : (chartAt (EuclideanSpace ℝ (Fin k)) p).symm (B x) ∈ (chartAt (EuclideanSpace ℝ (Fin k)) q).source := by
    have h := hy
    rw [surgeryCylinderSphereChart, realLinearModelChart_source] at h
    exact h
  have h := riemannianMetricCoordinateMatrix_scaled_chartChange unitSphereRoundRiemannianMetric p q B B x hx' hy'
  have hRound (v : Sphere F) : riemannianMetricCoordinateMatrix unitSphereRoundRiemannianMetric v B = Round k :=
    funext (unitSphereRoundRiemannianMetric_coordinateMatrix (n := k) v)
  rw [hRound p, hRound q] at h
  exact h.symm

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev Coord (I : Type*) := I → ℝ
private abbrev Field (I : Type*) := Coord I → Matrix I I ℝ
private abbrev Slice (I J : Type*) := Coord (I ⊕ J)
private abbrev Coll (I J : Type*) := Field (PUnit.{1} ⊕ (I ⊕ J))

set_option maxHeartbeats 2000000 in
/-- The two deformations of the geodesic collar respect product slice
transitions when the geodesic slices, induced base metric and round
factors do. The time profiles are shared across the overlap. -/
theorem coordinateSurgery_roundCollar_pullback
    (G G' : ℝ → Field (I ⊕ J)) (a a' : Field I) (b₀ b₀' b₁ b₁' : Field J)
    (f : Coord I → Coord I) (h : Coord J → Coord J) (z : Slice I J) (s ρ T₀ : ℝ) (r τ₀ τ₁ : ℝ → ℝ)
    (hf : DifferentiableAt ℝ f (firstCoordinateProjection z))
    (hh : DifferentiableAt ℝ h (secondCoordinateProjection z))
    (hA : coordinateMetricPullback a f (firstCoordinateProjection z) = a' (firstCoordinateProjection z))
    (hB₀ : coordinateMetricPullback b₀ h (secondCoordinateProjection z) = b₀' (secondCoordinateProjection z))
    (hB₁ : coordinateMetricPullback b₁ h (secondCoordinateProjection z) = b₁' (secondCoordinateProjection z))
    (hSlice : ∀ t, t = r s ∨ t = ρ → coordinateMetricPullback (G t) (coordinateProductMap f h) z = G' t z) :
    let A := fun x => ρ ^ 2 • a x
    let A' := fun x => ρ ^ 2 • a' x
    let H₀ := coordinateSurgeryCollarMetric G (productCoordinateMetric A b₀) ρ r τ₀
    let H₀' := coordinateSurgeryCollarMetric G' (productCoordinateMetric A' b₀') ρ r τ₀
    let B (t : ℝ) := productCoordinateMetric A (fun y => (1 - τ₁ t) • b₀ y + τ₁ t • b₁ y)
    let B' (t : ℝ) := productCoordinateMetric A' (fun y => (1 - τ₁ t) • b₀' y + τ₁ t • b₁' y)
    coordinateMetricPullback (coordinateSurgeryCollarWithBase H₀ B T₀)
      (coordinateCollarSliceMap (coordinateProductMap f h)) (collarCoordinatePoint s z) =
        coordinateSurgeryCollarWithBase H₀' B' T₀ (collarCoordinatePoint s z) := by
  intro A A' H₀ H₀' B B'
  let u := coordinateProductMap f h
  have hu : DifferentiableAt ℝ u z := by
    apply differentiableAt_pi.mpr
    intro i
    rcases i with i | i
    · exact (differentiableAt_apply i _).comp z
        (hf.comp z (firstCoordinateProjection (I := I) (J := J)).differentiableAt)
    · exact (differentiableAt_apply i _).comp z
        (hh.comp z (secondCoordinateProjection (I := I) (J := J)).differentiableAt)
  have hA' : coordinateMetricPullback A f (firstCoordinateProjection z) = A' (firstCoordinateProjection z) := by
    change coordinateMetricPullback (fun x => ρ ^ 2 • a x) f (firstCoordinateProjection z) = _
    simp only [coordinateMetricPullback, Matrix.mul_smul, Matrix.smul_mul, A']
    exact congrArg (fun v : Matrix I I ℝ => ρ ^ 2 • v) hA
  have hP : coordinateMetricPullback (productCoordinateMetric A b₀) u z = productCoordinateMetric A' b₀' z := by
    rw [coordinateMetricPullback_product A b₀ f h z hf hh]
    simp only [productCoordinateMetric, hA', hB₀]
  have hB (t : ℝ) : coordinateMetricPullback (B t) u z = B' t z := by
    change coordinateMetricPullback
      (productCoordinateMetric A (fun y => (1 - τ₁ t) • b₀ y + τ₁ t • b₁ y)) u z = _
    rw [coordinateMetricPullback_product _ _ _ _ _ hf hh]
    simp only [productCoordinateMetric, B', hA', coordinateMetricPullback_smul_add, hB₀, hB₁]
  apply coordinateSurgeryCollarWithBase_pullback H₀ H₀' B B' u s T₀ z hu
    (coordinateSurgeryCollarMetric_pullback G _ G' _ u s ρ z r τ₀ hu
      (hSlice _ (Or.inl rfl)) (hSlice _ (Or.inr rfl)) hP)
  exact hB _

end

end Uniruledness.AbelianCover
