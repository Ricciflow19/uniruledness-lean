import Uniruledness.AbelianCover.EuclideanSpinMonodromy
import Uniruledness.AbelianCover.EuclideanSpinStabilizer

/-! The Spin obstruction of a rotation loop survives adding a
trivial orthogonal direction. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Set Submodule
open scoped InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev A (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  CliffordAlgebra (negativeInnerProductForm E)
private abbrev S (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  spinGroup (negativeInnerProductForm E)
private abbrev W (u : sphere (0 : E) 1) := (ℝ ∙ u.val)ᗮ

local instance euclideanSpinLoopStabilizationNormedGroup : NormedAddCommGroup (A E) :=
  euclideanCliffordNormedGroup E
local instance euclideanSpinLoopStabilizationNormedSpace : NormedSpace ℝ (A E) :=
  euclideanCliffordNormedSpace E

/-- A rotation loop fixing a unit vector has the same triviality of
Spin monodromy as its restriction to the orthogonal complement. -/
theorem euclideanSpinLoopSign_eq_one_iff_orthogonal_restriction
    (u : sphere (0 : E) 1) (w : sphere (0 : W u) 1)
    (a : Path (euclideanSpinProjection (1 : S E)) (euclideanSpinProjection (1 : S E)))
    (b : Path (euclideanSpinProjection (1 : S (W u))) (euclideanSpinProjection (1 : S (W u))))
    (hFix : ∀ t, (a t).val u.val = u.val)
    (hAct : ∀ t (v : W u), (a t).val v.val = ((b t).val v).val) :
    euclideanSpinLoopSign u (FundamentalGroup.fromPath (.mk a)) = 1 ↔
      euclideanSpinLoopSign w (FundamentalGroup.fromPath (.mk b)) = 1 := by
  obtain ⟨B, hB, hB0⟩ := (euclideanSpinProjection_isCovering w).exists_path_lifts
    (b : C(unitInterval, EuclideanRotationSpace (W u))) (1 : S (W u)) b.source
  let f := euclideanOrthogonalInclusion u
  let A : C(unitInterval, S E) := ⟨cliffordSpinMap f ∘ B, (euclideanSpinMap_continuous f).comp B.continuous⟩
  have hA : euclideanSpinProjection ∘ A = a := by
    funext t
    apply Subtype.ext
    have hAction : (euclideanSpinProjection (cliffordSpinMap f (B t))).val.toLinearMap =
        (a t).val.toLinearMap := by
      apply linearMap_eq_of_orthogonal_and_unit u
      · exact (congrArg Subtype.val (euclideanSpinMap_orthogonal_fixes u (B t))).trans (hFix t).symm
      · intro v
        change (euclideanSpinProjection (cliffordSpinMap f (B t))).val (f v) = (a t).val v.val
        have hBt : euclideanSpinProjection (B t) = b t := congrFun hB t
        rw [euclideanSpinMap_action f, hBt]
        exact (hAct t v).symm
    ext v
    exact DFunLike.congr_fun hAction v
  have hA0 : A 0 = 1 := by
    change cliffordSpinMap f (B 0) = 1
    rw [hB0, map_one]
  rw [euclideanSpinLoopSign_eq_one_iff_lift_ends_at_one u a A hA hA0,
    euclideanSpinLoopSign_eq_one_iff_lift_ends_at_one w b B hB hB0]
  change cliffordSpinMap f (B 1) = 1 ↔ B 1 = 1
  rw [← map_one (cliffordSpinMap f)]
  exact (euclideanSpinMap_orthogonal_injective u).eq_iff

end

end Uniruledness.AbelianCover
