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

/-- A based homotopy of traces on the canonical circle loop
descends to a homotopy of the circle maps themselves. -/
theorem circle_homotopic_of_based_loop_homotopic {X : Type*} [TopologicalSpace X]
    {f g : C(Circle, X)} (hBase : f 1 = g 1)
    (h : (fundamentalCircleLoop.map f.continuous).Homotopic
      ((fundamentalCircleLoop.map g.continuous).cast hBase hBase)) :
    f.Homotopic g := by
  obtain ⟨H⟩ := h
  obtain ⟨K, hK⟩ := exists_circle_family_of_periodic_interval H.toContinuousMap
    (fun t => (H.source t).trans (H.target t).symm)
  let F := K.comp ⟨fun z : I × Circle => (z.1, Q.symm z.2),
    continuous_fst.prodMk (Q.symm.continuous.comp continuous_snd)⟩
  refine ⟨{
    toFun := F
    continuous_toFun := F.continuous
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro z
    obtain ⟨t, ht⟩ := unitIntervalCircle_surjective (Q.symm z)
    have hz : z = Q (unitIntervalCircle t) := (Q.apply_symm_apply z).symm.trans (congrArg Q ht.symm)
    change K (0, Q.symm z) = f z
    rw [← ht, hK, hz]
    exact H.apply_zero t
  · intro z
    obtain ⟨t, ht⟩ := unitIntervalCircle_surjective (Q.symm z)
    have hz : z = Q (unitIntervalCircle t) := (Q.apply_symm_apply z).symm.trans (congrArg Q ht.symm)
    change K (1, Q.symm z) = g z
    rw [← ht, hK, hz]
    exact H.apply_one t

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
