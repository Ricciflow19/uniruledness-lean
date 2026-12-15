import Uniruledness.AbelianCover.RotationalClutchingFrame
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! A based contraction of the interval loop descends to the
topological circle obtained by identifying the endpoints. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped unitInterval

noncomputable section

theorem unitIntervalCircle_zero : unitIntervalCircle 0 = 0 := QuotientAddGroup.mk_zero _

theorem unitIntervalCircle_one : unitIntervalCircle 1 = 0 := AddCircle.coe_period _

private def reduceIntervalEndpoint (t : I) : I := if t = 1 then 0 else t

private theorem reduceIntervalEndpoint_lt_one (t : I) : (reduceIntervalEndpoint t).val < 1 := by
  unfold reduceIntervalEndpoint
  split_ifs with h
  · exact zero_lt_one
  · exact lt_of_le_of_ne t.property.2 (fun he => h (Subtype.ext he))

private theorem unitIntervalCircle_reduce (t : I) :
    unitIntervalCircle (reduceIntervalEndpoint t) = unitIntervalCircle t := by
  unfold reduceIntervalEndpoint
  split_ifs with h
  · rw [h, unitIntervalCircle_zero, unitIntervalCircle_one]
  · rfl

private theorem unitIntervalCircle_eq_of_reduced {s t : I}
    (hs : s.val < 1) (ht : t.val < 1) (h : unitIntervalCircle s = unitIntervalCircle t) :
    s = t := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hs' : s.val ∈ Ico (0 : ℝ) (0 + 1) := by simpa using ⟨s.property.1, hs⟩
  have ht' : t.val ∈ Ico (0 : ℝ) (0 + 1) := by simpa using ⟨t.property.1, ht⟩
  exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico hs' ht').mp h)

/-- An endpoint-periodic continuous family of interval paths
descends jointly continuously to the circle. -/
theorem exists_circle_family_of_periodic_interval {Y X : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [TopologicalSpace X]
    (f : C(Y × I, X)) (hPeriodic : ∀ y, f (y, 0) = f (y, 1)) :
    ∃ g : C(Y × AddCircle (1 : ℝ), X), ∀ y t, g (y, unitIntervalCircle t) = f (y, t) := by
  let Q : C(Y × I, Y × AddCircle (1 : ℝ)) :=
    ⟨fun z => (z.1, unitIntervalCircle z.2), continuous_fst.prodMk (unitIntervalCircle.continuous.comp continuous_snd)⟩
  have hQ : IsQuotientMap Q := by
    apply Q.continuous.isClosedMap.isQuotientMap Q.continuous
    rintro ⟨y, a⟩
    obtain ⟨t, rfl⟩ := unitIntervalCircle_surjective a
    exact ⟨(y, t), rfl⟩
  have hRed (y : Y) (t : I) : f (y, reduceIntervalEndpoint t) = f (y, t) := by
    unfold reduceIntervalEndpoint
    split_ifs with h
    · exact h ▸ hPeriodic y
    · rfl
  have hFactor : FactorsThrough f Q := by
    rintro ⟨y, s⟩ ⟨y', t⟩ h
    have hy : y = y' := congrArg Prod.fst h
    subst y'
    have he : reduceIntervalEndpoint s = reduceIntervalEndpoint t :=
      unitIntervalCircle_eq_of_reduced (reduceIntervalEndpoint_lt_one s) (reduceIntervalEndpoint_lt_one t)
        ((unitIntervalCircle_reduce s).trans ((congrArg Prod.snd h).trans (unitIntervalCircle_reduce t).symm))
    exact (hRed y s).symm.trans ((congrArg (fun w => f (y, w)) he).trans (hRed y t))
  exact ⟨hQ.lift f hFactor, fun y t => ContinuousMap.congr_fun (hQ.lift_comp f hFactor) (y, t)⟩

/-- Every circle map into a simply connected space contracts
relative to the marked point. -/
theorem additiveCircle_homotopicRel_const_of_simplyConnected {X : Type*}
    [TopologicalSpace X] [SimplyConnectedSpace X] (f : C(AddCircle (1 : ℝ), X)) :
    f.HomotopicRel (ContinuousMap.const _ (f 0)) {0} := by
  let p : Path (f 0) (f 0) :=
    { toFun := fun t => f (unitIntervalCircle t)
      continuous_toFun := f.continuous.comp unitIntervalCircle.continuous
      source' := congrArg f unitIntervalCircle_zero
      target' := congrArg f unitIntervalCircle_one }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p (Path.refl (f 0))
  obtain ⟨K, hK⟩ := exists_circle_family_of_periodic_interval H.toContinuousMap
    (fun t => (H.source t).trans (H.target t).symm)
  refine ⟨{ toFun := K
            continuous_toFun := K.continuous
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro z
    obtain ⟨t, rfl⟩ := unitIntervalCircle_surjective z
    rw [hK]
    exact H.apply_zero t
  · intro z
    obtain ⟨t, rfl⟩ := unitIntervalCircle_surjective z
    rw [hK]
    exact H.apply_one t
  · intro t z hz
    have h : z = 0 := mem_singleton_iff.mp hz
    subst z
    change K (t, 0) = f 0
    exact (congrArg (fun q => K (t, q)) unitIntervalCircle_zero).symm.trans ((hK t 0).trans (H.source t))

end

end Uniruledness.AbelianCover
