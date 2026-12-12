import Mathlib.Topology.Homotopy.Lifting
import Uniruledness.AbelianCover.ToricExceptionalWallSpinObstruction

/-!
# The wall transition obstructs a Spin covering on a pair of frames
-/

namespace Uniruledness.AbelianCover

open CliffordAlgebra

noncomputable section

private abbrev S := Metric.sphere (0 : ℂ) 1
private abbrev Q := exceptionalWallQuadraticForm
private abbrev e := exceptionalWallRealBasis

variable {D Frame Lift : Type*} [TopologicalSpace D] [TopologicalSpace Frame]
  [TopologicalSpace Lift]

/-- A pair of lifts over the prescribed left and right frames at a point
of the equator. -/
abbrev ExceptionalWallFrameLiftPairs (p : Lift → Frame) (left right : C(D, Frame))
    (leftBoundary rightBoundary : C(S, D)) :=
  {a : S × Lift × Lift //
    p a.2.1 = left (leftBoundary a.1) ∧ p a.2.2 = right (rightBoundary a.1)}

/-- A covering of the two frames over simply connected parameter
domains cannot have a Spin-valued difference realizing the actual wall
transition on the equator. -/
theorem exceptionalWall_no_spinCoveringOnFrames
    [SimplyConnectedSpace D] [LocallyPathConnectedSpace D] (p : Lift → Frame)
    (hCover : IsCoveringMap p) (hSurj : Function.Surjective p)
    (left right : C(D, Frame)) (leftBoundary rightBoundary : C(S, D)) :
    letI : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ (CliffordAlgebra Q)
    ¬ ∃ d : C(ExceptionalWallFrameLiftPairs p left right leftBoundary rightBoundary, CliffordAlgebra Q),
      (∀ a, d a ∈ spinGroup Q) ∧
      ∀ (a : ExceptionalWallFrameLiftPairs p left right leftBoundary rightBoundary)
        (i : Fin 3) (j : Fin 2),
        d a * ι Q (e (i, j)) * star (d a) =
          ι Q (exceptionalWallRealCoordinates (toricExceptionalWallDerivative a.val.1.val
            (exceptionalWallComplexAxis (i, j)))) := by
  letI : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ (CliffordAlgebra Q)
  rintro ⟨d, hSpin, hAction⟩
  obtain ⟨x₀⟩ : Nonempty D := inferInstance
  obtain ⟨a, ha⟩ := hSurj (left x₀)
  obtain ⟨b, hb⟩ := hSurj (right x₀)
  obtain ⟨f, ⟨_, hf⟩, _⟩ := hCover.existsUnique_continuousMap_lifts left x₀ a ha
  obtain ⟨g, ⟨_, hg⟩, _⟩ := hCover.existsUnique_continuousMap_lifts right x₀ b hb
  let paired : C(S, ExceptionalWallFrameLiftPairs p left right leftBoundary rightBoundary) :=
    ⟨fun z => ⟨(z, f (leftBoundary z), g (rightBoundary z)),
        congrFun hf (leftBoundary z), congrFun hg (rightBoundary z)⟩, by
      apply Continuous.subtype_mk
      exact continuous_id.prodMk ((f.continuous.comp leftBoundary.continuous).prodMk
        (g.continuous.comp rightBoundary.continuous))⟩
  exact toricExceptionalWallDerivative_no_circleSpinLift ⟨d.comp paired, fun z => hSpin (paired z),
    fun z i j => hAction (paired z) i j⟩

end

end Uniruledness.AbelianCover
