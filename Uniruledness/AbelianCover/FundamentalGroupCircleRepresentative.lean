import Uniruledness.AbelianCover.CircleNullHomotopy
import Uniruledness.AbelianCover.FundamentalGroupProductModels

/-! Realize a specified fundamental group element by a continuous
map from the geometric circle. -/

namespace Uniruledness.AbelianCover

open Path.Homotopic.Quotient
open scoped unitInterval

noncomputable section

private abbrev Q := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)

private theorem circleParameter_zero : Q (unitIntervalCircle 0) = 1 := by
  rw [unitIntervalCircle_zero, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zero]

private theorem circleParameter_one : Q (unitIntervalCircle 1) = 1 := by
  rw [unitIntervalCircle_one, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zero]

/-- The canonical based loop of the unit circle. -/
def fundamentalCircleLoop : Path (1 : Circle) 1 where
  toFun t := Q (unitIntervalCircle t)
  continuous_toFun := Q.continuous.comp unitIntervalCircle.continuous
  source' := circleParameter_zero
  target' := circleParameter_one

/-- A based loop factors through the canonical circle loop. Its
homotopy class is the image of that circle class. -/
theorem exists_circle_map_representing_fundamentalGroup {X : Type*} [TopologicalSpace X]
    (x : X) (a : FundamentalGroup X x) :
    ∃ (f : C(Circle, X)) (hf : f 1 = x),
      FundamentalGroup.mapOfEq f hf (FundamentalGroup.fromPath (mk fundamentalCircleLoop)) = a := by
  obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath a)
  obtain ⟨f₀, hf₀⟩ := exists_circle_map_of_periodic_interval p.toContinuousMap (p.source.trans p.target.symm)
  let f := f₀.comp ⟨Q.symm, Q.symm.continuous⟩
  have hEval (t : I) : f (fundamentalCircleLoop t) = p t := by
    change f₀ (Q.symm (Q (unitIntervalCircle t))) = p t
    rw [Q.symm_apply_apply]
    exact DFunLike.congr_fun hf₀ t
  have hf : f 1 = x := by rw [← fundamentalCircleLoop.source, hEval, p.source]
  have hEq : (fundamentalCircleLoop.map f.continuous).cast hf.symm hf.symm = p :=
    DFunLike.ext _ _ hEval
  refine ⟨f, hf, ?_⟩
  rw [FundamentalGroup.mapOfEq_apply]
  change FundamentalGroup.fromPath ((Path.Homotopic.Quotient.map (mk fundamentalCircleLoop) f).cast hf.symm hf.symm) = a
  rw [← mk_map, ← mk_cast, hEq]
  exact congrArg FundamentalGroup.fromPath hp

end

end Uniruledness.AbelianCover
