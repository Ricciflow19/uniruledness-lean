import Uniruledness.AbelianCover.NormalizationExceptionalWallTangentMetric
import Uniruledness.AbelianCover.NormalizationStableWallMonodromy

/-! Stabilizing the actual normalization tangent frames adds identity
columns and gives the rotation loop computed by Spin monodromy. -/

namespace Uniruledness.AbelianCover

open Function Matrix Module Set

noncomputable section

private abbrev J := Fin 3 × Fin 2
private abbrev D := Metric.closedBall (0 : ℂ) 1
private abbrev Index (K : Type*) := J ⊕ K
private abbrev TangentModel (K : Type*) := (Fin 3 → ℂ) × (K → ℝ)

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The actual raw tangent frame with independent trivial directions
added as a direct product. -/
def normalizationStableWallRawFrame (e : Fin 2) (z : D) : (Index K → ℝ) →ₗ[ℝ] TangentModel K :=
  ((normalizationWallRawFrame e z).comp (LinearMap.pi fun j => LinearMap.proj (Sum.inl j))).prod
    (LinearMap.pi fun j => LinearMap.proj (Sum.inr j))

omit [Fintype K] [DecidableEq K] in
/-- Every stabilized raw wall frame is linearly independent. -/
theorem normalizationStableWallRawFrame_injective (e : Fin 2) (z : D) :
    Injective (normalizationStableWallRawFrame (K := K) e z) := by
  intro a b h
  have hl : (fun j : J => a (Sum.inl j)) = (fun j : J => b (Sum.inl j)) :=
    normalizationWallRawFrame_injective e z (congrArg Prod.fst h)
  have hr : (fun k : K => a (Sum.inr k)) = (fun k : K => b (Sum.inr k)) := congrArg Prod.snd h
  funext j
  rcases j with j | j
  · exact congrFun hl j
  · exact congrFun hr j

omit [DecidableEq K] in
private theorem stableWallColumn_left (t : ℝ) (j : J) :
    (fun k : J => normalizationExceptionalWallStabilizedColumn (K := K) (exceptionalWallCircle t) (Sum.inl j) (Sum.inl k)) =
      (exceptionalWallEquatorMatrix (exceptionalWallUnitCirclePath t)).mulVecLin (Pi.single j 1) := by
  let z := exceptionalWallUnitCirclePath t
  change normalizationExceptionalWallRealTransition z.val (exceptionalWallComplexAxis j) =
    (exceptionalWallEquatorMatrix z).mulVecLin (Pi.single j 1)
  rw [normalizationExceptionalWallRealTransition_eq z.val (exceptionalWallBoundary_ne_zero z),
    Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rfl

/-- The Spin projection sends each east-disc frame column to the
coordinates of the same vector in the west-disc frame. -/
theorem normalizationStableWallRawFrame_spinColumn (t : ℝ) (j : Index K) :
    let z := exceptionalWallUnitCirclePath t
    normalizationStableWallRawFrame 1 (exceptionalWallRightBoundary z)
      (WithLp.ofLp ((euclideanSpinProjection (stableWallSpinPath (K := K) t)).val (EuclideanSpace.single j 1))) =
    normalizationStableWallRawFrame 0 (exceptionalWallLeftBoundary z) (Pi.single j 1) := by
  let z := exceptionalWallUnitCirclePath t
  rw [stableWallSpinPath_action_single]
  change normalizationStableWallRawFrame 1 (exceptionalWallRightBoundary z)
    (normalizationExceptionalWallStabilizedColumn (K := K) (exceptionalWallCircle t) j) =
      normalizationStableWallRawFrame 0 (exceptionalWallLeftBoundary z) (Pi.single j 1)
  rcases j with a | k
  · apply Prod.ext
    · change normalizationWallRawFrame 1 (exceptionalWallRightBoundary z)
        (fun i : J => normalizationExceptionalWallStabilizedColumn (exceptionalWallCircle t) (Sum.inl a) (Sum.inl i : Index K)) =
          normalizationWallRawFrame 0 (exceptionalWallLeftBoundary z) (fun i : J => (Pi.single (Sum.inl a : Index K) (1 : ℝ) : Index K → ℝ) (Sum.inl i))
      have hAxis : (fun i : J => (Pi.single (Sum.inl a : Index K) (1 : ℝ) : Index K → ℝ) (Sum.inl i)) = Pi.single a 1 := by
        funext i
        simp [Pi.single_apply]
      rw [stableWallColumn_left, hAxis, normalizationWallRawFrame_eq_on_equator]
      rfl
    · funext i
      change (0 : ℝ) = (Pi.single (Sum.inl a : Index K) (1 : ℝ) : Index K → ℝ) (Sum.inr i)
      simp [Pi.single_apply]
  · apply Prod.ext
    · have ha : (fun i : J => (Pi.single (Sum.inr k : Index K) (1 : ℝ) : Index K → ℝ) (Sum.inl i)) = 0 := by
        funext i
        simp [Pi.single_apply]
      change normalizationWallRawFrame 1 (exceptionalWallRightBoundary z)
        (fun i : J => stabilizedExceptionalWallBasis (Sum.inr k : Index K) (Sum.inl i)) =
          normalizationWallRawFrame 0 (exceptionalWallLeftBoundary z) (fun i : J => (Pi.single (Sum.inr k : Index K) (1 : ℝ) : Index K → ℝ) (Sum.inl i))
      simp only [stabilizedExceptionalWallBasis, Pi.basisFun_apply, ha, map_zero]
    · funext i
      change stabilizedExceptionalWallBasis (Sum.inr k : Index K) (Sum.inr i) =
        (Pi.single (Sum.inr k : Index K) (1 : ℝ) : Index K → ℝ) (Sum.inr i)
      rw [stabilizedExceptionalWallBasis, Pi.basisFun_apply]

end

end Uniruledness.AbelianCover
