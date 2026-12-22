import Uniruledness.AbelianCover.NormalizationStableWallSpin
import Uniruledness.AbelianCover.EuclideanSpinMonodromy
import Uniruledness.AbelianCover.EuclideanRotationGroup

/-! The stable exceptional-wall tangent transition is the nontrivial
based loop of oriented rotations, as seen by Spin monodromy. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Module Set Topology

noncomputable section

private abbrev I (K : Type*) := (Fin 3 × Fin 2) ⊕ K
private abbrev E (K : Type*) := EuclideanSpace ℝ (I K)
private abbrev A (K : Type*) [Fintype K] := CliffordAlgebra (negativeInnerProductForm (E K))
private abbrev S (K : Type*) [Fintype K] := spinGroup (negativeInnerProductForm (E K))

variable {K : Type*} [Fintype K] [DecidableEq K]

local instance stableWallMonodromyNormedGroup : NormedAddCommGroup (A K) := euclideanCliffordNormedGroup (E K)
local instance stableWallMonodromyNormedSpace : NormedSpace ℝ (A K) := euclideanCliffordNormedSpace (E K)
local instance stableWallMonodromyContinuousMul : ContinuousMul (A K) := euclideanClifford_continuousMul (E K)
local instance stableWallMonodromyTopologicalGroup : IsTopologicalGroup (S K) := euclideanSpin_isTopologicalGroup

private abbrev Q := stabilizedExceptionalWallQuadraticForm (K := K)
private abbrev P := negativeInnerProductForm (E K)
private abbrev b := stabilizedExceptionalWallBasis (K := K)
private abbrev uRaw (i : Fin 3) := b (K := K) (Sum.inl (i, 0))
private abbrev vRaw (i : Fin 3) := b (K := K) (Sum.inl (i, 1))

private def wallIsometry : (Q (K := K)).IsometryEquiv (P (K := K)) where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (I K → ℝ)).symm
  map_app' v := by
    change P ((WithLp.linearEquiv 2 ℝ (I K → ℝ)).symm v) = Q v
    rw [negativeInnerProductForm_apply, EuclideanSpace.real_norm_sq_eq]
    change -(∑ j : I K, v j ^ 2) =
      QuadraticMap.weightedSumSquares ℝ (fun _ : I K => (-1 : ℝ)) v
    rw [QuadraticMap.weightedSumSquares_apply, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [smul_eq_mul, pow_two]

private def rawSpinPath (t : ℝ) : spinGroup (Q (K := K)) :=
  ⟨exceptionalWallSpinPath Q uRaw vRaw t, exceptionalWallSpinPath_mem_spin Q uRaw vRaw
    (fun _ => stabilizedExceptionalWallBasis_unit _) (fun _ => stabilizedExceptionalWallBasis_unit _)
    (fun i => stabilizedExceptionalWallBasis_orthogonal (by
      intro h
      exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (Sum.inl.inj h)))) t⟩

/-- The spin lift of the stabilized exceptional-wall transition in
Euclidean coordinates, before basing the path at the identity. -/
def stableWallSpinPath (t : ℝ) : S K := cliffordSpinMap wallIsometry.toIsometry (rawSpinPath t)

private theorem stableWallSpinPath_add_one (t : ℝ) :
    (stableWallSpinPath (K := K) (t + 1)).val = -(stableWallSpinPath (K := K) t).val := by
  change CliffordAlgebra.map wallIsometry.toIsometry (exceptionalWallSpinPath Q uRaw vRaw (t + 1)) =
    -CliffordAlgebra.map wallIsometry.toIsometry (exceptionalWallSpinPath Q uRaw vRaw t)
  rw [exceptionalWallSpinPath_add_one, map_neg]

private theorem stableWallSpinPath_continuous : Continuous (stableWallSpinPath (K := K)) := by
  let f := wallIsometry (K := K)
  let iC := (ι (P (K := K))).continuous_of_finiteDimensional
  have hAngle (i : Fin 3) : Continuous (fun t => exceptionalWallSpinHalfAngle t i) := by
    fin_cases i <;> simp [exceptionalWallSpinHalfAngle] <;> fun_prop
  have hR (j : Fin 3) : Continuous (fun t => CliffordAlgebra.map f.toIsometry
      (cliffordPlaneRotor Q (uRaw j) (vRaw j) (exceptionalWallSpinHalfAngle t j))) := by
    simp only [cliffordPlaneRotor, map_mul, map_apply_ι]
    have hC : Continuous (fun t => f (Real.cos (exceptionalWallSpinHalfAngle t j) • uRaw j +
        Real.sin (exceptionalWallSpinHalfAngle t j) • vRaw j)) := by
      simp only [map_add, map_smul]
      exact ((Real.continuous_cos.comp (hAngle j)).smul continuous_const).add
        ((Real.continuous_sin.comp (hAngle j)).smul continuous_const)
    exact (iC.comp hC).mul continuous_const
  apply Continuous.subtype_mk
  simp only [rawSpinPath, exceptionalWallSpinPath, map_mul]
  exact ((hR 0).mul (hR 1)).mul (hR 2)

/-- The Euclidean rotation under the lifted path has the actual
stabilized tangent transition as its coordinate columns. -/
theorem stableWallSpinPath_action_column (t : ℝ) (j : I K) :
    (euclideanSpinProjection (stableWallSpinPath t)).val (wallIsometry (b j)) =
      wallIsometry (normalizationExceptionalWallStabilizedColumn (exceptionalWallCircle t) j) := by
  let f := wallIsometry (K := K)
  apply euclideanClifford_vector_injective
  change ι P (cliffordSpinLinearAction P euclideanClifford_vector_injective (stableWallSpinPath t) (f (b j))) =
    ι P (f (normalizationExceptionalWallStabilizedColumn (exceptionalWallCircle t) j))
  rw [cliffordSpinLinearAction_ι]
  let F := CliffordAlgebra.map f.toIsometry
  let r := (rawSpinPath (K := K) t).val
  change F r * ι P (f.toIsometry (b j)) * star (F r) =
    ι P (f.toIsometry (normalizationExceptionalWallStabilizedColumn (exceptionalWallCircle t) j))
  rw [← map_apply_ι f.toIsometry (normalizationExceptionalWallStabilizedColumn (exceptionalWallCircle t) j)]
  change F r * ι P (f.toIsometry (b j)) * star (F r) = F _
  rw [← map_apply_ι f.toIsometry (b j)]
  change F r * F (ι Q (b j)) * star (F r) = F _
  rw [← cliffordMap_star, ← map_mul, ← map_mul]
  exact congrArg F (normalizationExceptionalWallStableSpinPath_column t j)

/-- The stabilization columns, now expressed in the standard
Euclidean basis. -/
theorem stableWallSpinPath_action_single (t : ℝ) (j : I K) :
    (euclideanSpinProjection (stableWallSpinPath t)).val (EuclideanSpace.single j 1) =
      WithLp.toLp 2 (normalizationExceptionalWallStabilizedColumn (exceptionalWallCircle t) j) := by
  have h : wallIsometry (b j) = EuclideanSpace.single j 1 := by
    change WithLp.toLp 2 (stabilizedExceptionalWallBasis j) = _
    simp [stabilizedExceptionalWallBasis, Pi.basisFun_apply, EuclideanSpace.single]
  rw [← h, stableWallSpinPath_action_column]
  rfl

private def basedSpinPath (t : ℝ) : S K := stableWallSpinPath t * (stableWallSpinPath 0)⁻¹

private theorem basedSpinPath_zero : basedSpinPath (K := K) 0 = 1 := mul_inv_cancel _

private theorem basedSpinPath_one_val : (basedSpinPath (K := K) 1).val = -1 := by
  have h := stableWallSpinPath_add_one (K := K) 0
  rw [zero_add] at h
  change (stableWallSpinPath (K := K) 1).val * ((stableWallSpinPath (K := K) 0)⁻¹).val = -1
  rw [h, neg_mul]
  exact congrArg Neg.neg (congrArg Subtype.val (mul_inv_cancel (stableWallSpinPath (K := K) 0)))

private theorem basedSpinPath_projection_one :
    euclideanSpinProjection (basedSpinPath (K := K) 1) = euclideanSpinProjection 1 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  apply euclideanClifford_vector_injective
  change ι P (cliffordSpinLinearAction P euclideanClifford_vector_injective (basedSpinPath (K := K) 1) v) =
    ι P (cliffordSpinLinearAction P euclideanClifford_vector_injective 1 v)
  rw [cliffordSpinLinearAction_ι, cliffordSpinLinearAction_ι, basedSpinPath_one_val]
  simp

private def basedLift : C(unitInterval, S K) :=
  ⟨fun t => basedSpinPath t.val,
    (stableWallSpinPath_continuous.mul continuous_const).comp continuous_subtype_val⟩

/-- The exceptional-wall adjacent tangent frames, with the initial
rotation divided out on the right, define this based loop. -/
def stableWallRotationLoop : Path (euclideanSpinProjection (1 : S K)) (euclideanSpinProjection (1 : S K)) where
  toFun t := euclideanSpinProjection (basedLift t)
  continuous_toFun := euclideanSpinProjection_continuous.comp basedLift.continuous
  source' := congrArg euclideanSpinProjection basedSpinPath_zero
  target' := basedSpinPath_projection_one

/-- The based wall loop divides the rotation at time zero out on
the right. -/
theorem stableWallRotationLoop_apply_operator (t : unitInterval) :
    (stableWallRotationLoop (K := K) t).val =
      (euclideanSpinProjection (stableWallSpinPath (K := K) t.val)).val *
        (euclideanSpinProjection (stableWallSpinPath (K := K) 0)).val.adjoint := by
  change (euclideanSpinProjectionHom (stableWallSpinPath (K := K) t.val *
    (stableWallSpinPath (K := K) 0)⁻¹)).val = _
  rw [map_mul, map_inv]
  rfl

private def baseSpherePoint : sphere (0 : E K) 1 :=
  ⟨EuclideanSpace.single (Sum.inl (0, 0)) 1, by simp⟩

/-- The stabilized exceptional-wall loop lifts from `1` to `-1`, so
its Spin monodromy is nontrivial. -/
theorem stableWallRotationLoop_spinSign_ne_one :
    euclideanSpinLoopSign (baseSpherePoint (K := K))
      (FundamentalGroup.fromPath (.mk stableWallRotationLoop)) ≠ 1 := by
  intro h
  have hFinal := (euclideanSpinLoopSign_eq_one_iff_lift_ends_at_one baseSpherePoint stableWallRotationLoop
    basedLift rfl basedSpinPath_zero).mp h
  have hNeg : (-1 : A K) = 1 := basedSpinPath_one_val.symm.trans (congrArg Subtype.val hFinal)
  have hReal : (-1 : ℝ) = 1 := FaithfulSMul.algebraMap_injective ℝ (A K) (by simpa using hNeg)
  norm_num at hReal

/-- The actual exceptional-wall transition is non-nullhomotopic
through oriented rotations after stabilization by any finite rank. -/
theorem stableWallRotationLoop_ne_one :
    FundamentalGroup.fromPath (.mk (stableWallRotationLoop (K := K))) ≠ 1 := by
  intro h
  exact stableWallRotationLoop_spinSign_ne_one (K := K) (by rw [h, map_one])

end

end Uniruledness.AbelianCover
