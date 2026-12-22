import Uniruledness.AbelianCover.NormalizationStableWallRawFrame
import Uniruledness.AbelianCover.NormalizationWallSphereDiskCharts
import Uniruledness.AbelianCover.OnePointComplexProjectionObstruction
import Uniruledness.AbelianCover.GramProjectionFrameChange
import Uniruledness.AbelianCover.TwoChartFrameClutching

/-! The actual exceptional sphere gives an odd second-homotopy
obstruction in a compatible projection model of stabilized tangent data. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Module Set Submodule Topology unitInterval
open scoped OnePoint Topology.Homotopy

noncomputable section

private abbrev D := closedBall (0 : ℂ) 1
private abbrev FrameIndex (K : Type*) := (Fin 3 × Fin 2) ⊕ K
private abbrev V (K : Type*) := (Fin 3 → ℂ) × (K → ℝ)
private abbrev Coord (K : Type*) := EuclideanSpace ℝ (FrameIndex K)
private abbrev A (K : Type*) [Fintype K] := CliffordAlgebra (negativeInnerProductForm (Coord K))

variable {K : Type*} [Fintype K] [DecidableEq K]
variable {X : Type*} [TopologicalSpace X]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local instance normalizationStableWallProjectionNormedGroup : NormedAddCommGroup (A K) :=
  euclideanCliffordNormedGroup (Coord K)
local instance normalizationStableWallProjectionNormedSpace : NormedSpace ℝ (A K) :=
  euclideanCliffordNormedSpace (Coord K)

omit [DecidableEq K] in
private theorem wall_stable_index_rank : 3 ≤ Fintype.card (FrameIndex K) := by
  simp only [FrameIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Map the actual stabilized wall frame into the coordinates of a
projection model. -/
def normalizationProjectedWallRawFrame (L : normalizationComplexPoints → V K →ₗ[ℝ] E)
    (e : Fin 2) (z : D) (j : FrameIndex K) : E :=
  L (normalizationExceptionalWallAffineLift e z.val)
    (normalizationStableWallRawFrame e z (Pi.single j 1))

omit [FiniteDimensional ℝ E] in
private theorem wallRawProjected_linearIndependent (L : normalizationComplexPoints → V K →ₗ[ℝ] E)
    (hL : ∀ q, Injective (L q)) (e : Fin 2) (z : D) : LinearIndependent ℝ (normalizationProjectedWallRawFrame L e z) := by
  let T := (L (normalizationExceptionalWallAffineLift e z.val)).comp (normalizationStableWallRawFrame e z)
  have hT : Injective T := (hL _).comp (normalizationStableWallRawFrame_injective e z)
  have h := (Pi.basisFun ℝ (FrameIndex K)).linearIndependent.map' T (LinearMap.ker_eq_bot.mpr hT)
  have hEq : (fun j => T ((Pi.basisFun ℝ (FrameIndex K)) j)) = normalizationProjectedWallRawFrame L e z := by
    funext j
    rw [Pi.basisFun_apply]
    rfl
  exact hEq ▸ h

omit [FiniteDimensional ℝ E] in
private theorem wallRawProjected_change (L : normalizationComplexPoints → V K →ₗ[ℝ] E) (t : ℝ) :
    let z := exceptionalWallUnitCirclePath t
    normalizationProjectedWallRawFrame L 0 (exceptionalWallLeftBoundary z) =
      transformOrthonormalFrame (normalizationProjectedWallRawFrame L 1 (exceptionalWallRightBoundary z))
        (euclideanSpinProjection (stableWallSpinPath (K := K) t)).val := by
  intro z
  funext j
  let w := (euclideanSpinProjection (stableWallSpinPath (K := K) t)).val (EuclideanSpace.single j 1)
  have hSum : (∑ i, w i • (Pi.single i (1 : ℝ) : FrameIndex K → ℝ)) = WithLp.ofLp w := by
    funext i
    simp [Pi.single_apply, mul_ite]
  change L (normalizationExceptionalWallAffineLift 0 (exceptionalWallLeftBoundary z).val)
      (normalizationStableWallRawFrame 0 (exceptionalWallLeftBoundary z) (Pi.single j 1)) =
    ∑ i, w i • L (normalizationExceptionalWallAffineLift 1 (exceptionalWallRightBoundary z).val)
      (normalizationStableWallRawFrame 1 (exceptionalWallRightBoundary z) (Pi.single i 1))
  rw [normalizationExceptionalWallBoundaries_agree z, ← normalizationStableWallRawFrame_spinColumn t j]
  change L _ (normalizationStableWallRawFrame 1 (exceptionalWallRightBoundary z) (WithLp.ofLp w)) = _
  conv_lhs => rw [← hSum]
  simp only [map_sum, map_smul]

/-- In any projection model compatible with the stabilized tangent
frames along the actual wall, the exceptional sphere represents an
odd Spin obstruction. -/
theorem normalizationStableWall_projectionSpinSign_ne_one
    (f : C(normalizationComplexPoints, X))
    (P : BasedEuclideanProjectionFamily X E (f (normalizationExceptionalWallSphere ∞)) (FrameIndex K))
    (u : sphere (0 : Coord K) 1) (L : normalizationComplexPoints → V K →ₗ[ℝ] E)
    (hL : ∀ q, Injective (L q)) (hRange : ∀ q, (L q).range ≤ (P.projector (f q)).toLinearMap.range)
    (hContinuous : ∀ e, Continuous (normalizationProjectedWallRawFrame L e)) :
    P.secondHomotopySpinSign u wall_stable_index_rank
      (Quotient.mk'' (onePointComplexGenLoop (f.comp normalizationExceptionalWallSphere) rfl)) ≠ 1 := by
  let : SimplyConnectedSpace D := exceptionalWallUnitDisk_simplyConnected
  let sphereMap := f.comp normalizationExceptionalWallSphere
  have hRank : 3 ≤ Fintype.card (FrameIndex K) := wall_stable_index_rank
  intro hZero
  obtain ⟨B, _, hB, hBSpan⟩ := (P.sphereSpinSign_eq_one_iff_frame u hRank sphereMap rfl).mp hZero
  let N (e : Fin 2) : C(D, FrameIndex K → E) :=
    ⟨fun z => gramNormalizeFrame (normalizationProjectedWallRawFrame L e z),
      continuous_gramNormalizeFrame (hContinuous e) (wallRawProjected_linearIndependent L hL e)⟩
  have hN (e : Fin 2) (z : D) : Orthonormal ℝ (N e z) :=
    gramNormalizeFrame_orthonormal (wallRawProjected_linearIndependent L hL e z)
  have hNSpan (e : Fin 2) (z : D) : Submodule.span ℝ (range (N e z)) =
      (P.projector (f (normalizationExceptionalWallAffineLift e z.val))).toLinearMap.range := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      exact hRange _ ⟨_, rfl⟩
    · rw [P.rank, finrank_span_eq_card (hN e z).linearIndependent]
  let C (e : Fin 2) := B.comp (wallSphereDiskChart e)
  have hC (e : Fin 2) (z : D) : Orthonormal ℝ (C e z) := hB (wallSphereDiskChart e z)
  have hSame (e : Fin 2) (z : D) : Submodule.span ℝ (range (N e z)) = Submodule.span ℝ (range (C e z)) := by
    rw [hNSpan]
    change _ = Submodule.span ℝ (range (B (wallSphereDiskChart e z)))
    rw [hBSpan]
    change _ = (P.projector (f (normalizationExceptionalWallSphere (wallSphereDiskChart e z)))).toLinearMap.range
    rw [normalizationExceptionalWallSphere_diskChart]
  let l := wallDiskEquatorLoop 1
  let r := wallDiskEquatorLoop 0
  have hCommon (t : unitInterval) : C 1 (l t) = C 0 (r t) := by
    change B (wallSphereDiskChart 1 (exceptionalWallRightBoundary (exceptionalWallUnitCirclePath t.val))) =
      B (wallSphereDiskChart 0 (exceptionalWallLeftBoundary (exceptionalWallUnitCirclePath t.val)))
    rw [wallSphereDiskChart_equator]
  let T (t : ℝ) := (euclideanSpinProjection (stableWallSpinPath (K := K) t)).val
  have hT (t : ℝ) : Isometry (T t) := (euclideanSpinProjection (stableWallSpinPath (K := K) t)).property.1
  have hMatch (t : unitInterval) : N 0 (r t) = transformOrthonormalFrame (N 1 (l t)) (T t.val) := by
    let z := exceptionalWallUnitCirclePath t.val
    change gramNormalizeFrame (normalizationProjectedWallRawFrame L 0 (exceptionalWallLeftBoundary z)) =
      transformOrthonormalFrame (gramNormalizeFrame (normalizationProjectedWallRawFrame L 1 (exceptionalWallRightBoundary z))) (T t.val)
    rw [wallRawProjected_change L t.val]
    exact gramNormalizeFrame_transformOrthonormalFrame
      (wallRawProjected_linearIndependent L hL 1 (exceptionalWallRightBoundary z)) (hT t.val)
  have hCoord (t : unitInterval) : orthonormalFrameCoordinateMap (N 1 (l t)) (N 0 (r t)) = T t.val := by
    rw [hMatch]
    exact orthonormalFrameCoordinateMap_transform (hN 1 (l t)) (hT t.val)
  have hMon := twoChartFrameClutching_spinSign_eq_one l r (N 1) (C 1) (N 0) (C 0)
    (hN 1) (hC 1) (hN 0) (hC 0) (hSame 1) (hSame 0) hCommon u hRank (stableWallRotationLoop (K := K))
    (fun t => by
      have hInitial := hCoord 0
      rw [l.source, r.source] at hInitial
      rw [hCoord, hInitial, stableWallRotationLoop_apply_operator]
      rfl)
  have hRank' : 3 ≤ Module.finrank ℝ (Coord K) := by rwa [finrank_euclideanSpace]
  exact stableWallRotationLoop_ne_one (K := K)
    ((euclideanSpinLoopSign_eq_one_iff_nullhomotopic u hRank' _).mp hMon)

/-- The exceptional sphere supplies an odd class in the image of the
normalization's second homotopy group in the ambient one. -/
theorem normalizationStableWall_projectionObstruction_odd_in_image
    (f : C(normalizationComplexPoints, X))
    (P : BasedEuclideanProjectionFamily X E (f (normalizationExceptionalWallSphere ∞)) (FrameIndex K))
    (u : sphere (0 : Coord K) 1) (L : normalizationComplexPoints → V K →ₗ[ℝ] E)
    (hL : ∀ q, Injective (L q)) (hRange : ∀ q, (L q).range ≤ (P.projector (f q)).toLinearMap.range)
    (hContinuous : ∀ e, Continuous (normalizationProjectedWallRawFrame L e)) :
    let inc := (homotopyGroupInducedMap (N := Fin 2) f rfl).toAdditive
    ∃ a, P.secondHomotopySpinObstruction u wall_stable_index_rank (inc a) = 1 := by
  intro inc
  let p := onePointComplexGenLoop normalizationExceptionalWallSphere rfl
  let a := Additive.ofMul (Quotient.mk'' p :
    HomotopyGroup (Fin 2) normalizationComplexPoints (normalizationExceptionalWallSphere ∞))
  refine ⟨a, ?_⟩
  have hOdd := normalizationStableWall_projectionSpinSign_ne_one f P u L hL hRange hContinuous
  have h : P.secondHomotopySpinObstruction u wall_stable_index_rank (inc a) ≠ 0 := hOdd
  have hValues (x : ZMod 2) : x = 0 ∨ x = 1 := by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact (hValues _).resolve_left h

/-- With the actual wall class providing odd obstruction, every
relative second-homotopy class has a representative whose projection
frame extends relative to the boundary. -/
theorem normalizationStableWall_relativePiTwo_has_framed_representatives
    (f : C(normalizationComplexPoints, X))
    (P : BasedEuclideanProjectionFamily X E (f (normalizationExceptionalWallSphere ∞)) (FrameIndex K))
    (u : sphere (0 : Coord K) 1) (L : normalizationComplexPoints → V K →ₗ[ℝ] E)
    (hL : ∀ q, Injective (L q)) (hRange : ∀ q, (L q).range ≤ (P.projector (f q)).toLinearMap.range)
    (hContinuous : ∀ e, Continuous (normalizationProjectedWallRawFrame L e)) :
    let inc := (homotopyGroupInducedMap (N := Fin 2) f rfl).toAdditive
    ∀ q : Additive (HomotopyGroup (Fin 2) X (f (normalizationExceptionalWallSphere ∞))) ⧸ inc.range,
      ∃ p : GenLoop (Fin 2) X (f (normalizationExceptionalWallSphere ∞)),
        QuotientAddGroup.mk' inc.range (Additive.ofMul (Quotient.mk'' p)) = q ∧
        ∃ F : ProjectionSquareFrame (P.square p) P.frame, ∀ t, F.frame (1, t) = P.frame :=
  P.relativePiTwo_has_framed_representatives u wall_stable_index_rank f rfl
    (normalizationStableWall_projectionObstruction_odd_in_image f P u L hL hRange hContinuous)

end

end Uniruledness.AbelianCover
