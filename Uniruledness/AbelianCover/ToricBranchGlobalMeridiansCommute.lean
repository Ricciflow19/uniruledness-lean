import Uniruledness.AbelianCover.ToricBranchCrossingMeridianRelations
import Uniruledness.AbelianCover.ToricBranchGlobalMeridians
import Uniruledness.AbelianCover.ToricBranchTransverseMeridianComparison

/-!
# Commutativity of the actual global branch-complement group
-/

namespace Uniruledness.AbelianCover

open Path.Homotopic.Quotient

noncomputable section

private abbrev f := toricBranchLinePuncturedMap

private theorem chamberMeridian_eq_transverse (i : Fin 4) :
    toricBranchChamberMeridianClass i 5 =
      FundamentalGroup.fromPath (mk ((toricBranchTransverseMovingMeridian i).map f.continuous)) := by
  let p := toricBranchTransverseMovingParameters i
  have hp : p.val.1 = 0 := rfl
  have h₀ : (toricBranchChamberParameters i 5).val.1 = 0 := rfl
  have hNo : ∀ k, k ≠ i → (toricBranchArrangementCollision i k : ℝ) ∉ Set.Icc
      (toricBranchChamberParameters i 5).val.1 p.val.1 := by
    intro k hk h
    have hz : (toricBranchArrangementCollision i k : ℝ) = 0 := by
      exact le_antisymm (h.2.trans_eq hp) (h₀.symm.trans_le h.1)
    have hh := (toricBranchArrangementRealPuncture_eq_iff_collision hk.symm (0 : ℝ)).mpr hz.symm
    have hSep := p.property.2 k hk
    change (1 / 8 : ℝ) < |toricBranchArrangementRealPuncture i 0 - toricBranchArrangementRealPuncture k 0| at hSep
    rw [hh, sub_self, abs_zero] at hSep
    norm_num at hSep
  have hEq := toricBranchFixedMovingMeridianClass_eq_of_no_collision i _ p
    (h₀.trans hp.symm).le hNo
  change toricBranchFixedMovingMeridianClass i (toricBranchChamberParameters i 5) = _
  rw [hEq, toricBranchFixedMovingMeridianClass_eq_fromPath_of_zero i p hp]
  apply congrArg FundamentalGroup.fromPath
  apply congrArg mk
  apply DFunLike.ext
  intro t
  change toricBranchArrangementRealComplementMap (toricBranchMovingMeridian i p t) =
    f (toricBranchTransverseMovingMeridian i t)
  exact DFunLike.congr_fun (toricBranchTransverseMovingMeridian_map i).symm t

private theorem transported_transverse_moving_meridians_commute (i k : Fin 4) :
    let R := toricBranchTransverseChangeBasepoint.map f.continuous
    let p := (toricBranchTransverseMovingMeridian i).map f.continuous
    let q := (toricBranchTransverseMovingMeridian k).map f.continuous
    Commute (FundamentalGroup.fromPath (mk ((R.trans p).trans R.symm)))
      (FundamentalGroup.fromPath (mk ((R.trans q).trans R.symm))) := by
  have h := toricBranchChamberMeridianClasses_commute i k
  rw [chamberMeridian_eq_transverse i, chamberMeridian_eq_transverse k] at h
  let R := toricBranchTransverseChangeBasepoint.map f.continuous
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath R.symm
  have he := h.map e.toMonoidHom
  change Commute (e (FundamentalGroup.fromPath (mk ((toricBranchTransverseMovingMeridian i).map f.continuous))))
    (e (FundamentalGroup.fromPath (mk ((toricBranchTransverseMovingMeridian k).map f.continuous)))) at he
  rw [fundamentalGroup_conjugate_fromPath, fundamentalGroup_conjugate_fromPath] at he
  exact he

set_option maxRecDepth 3072 in
set_option maxHeartbeats 21000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The four global rectangular meridians commute pairwise. -/
theorem toricBranchGlobalMeridianClasses_commute (j l : Fin 4) :
    Commute (toricBranchGlobalMeridianClass j) (toricBranchGlobalMeridianClass l) := by
  let m := FundamentalGroup.map f toricBranchLineMeridianBasepoint
  have hPower (a : Fin 4) :
      ∃ n : ℤ, toricBranchGlobalMeridianClass a =
        (FundamentalGroup.fromPath (mk (((toricBranchTransverseChangeBasepoint.map f.continuous).trans
          ((toricBranchTransverseMovingMeridian (Fin.rev a)).map f.continuous)).trans
            (toricBranchTransverseChangeBasepoint.map f.continuous).symm))) ^ n := by
    obtain ⟨n, hn⟩ := toricBranchTransverseRectangleMeridian_is_zpow_moving (Fin.rev a)
    rw [Fin.rev_rev] at hn
    have h := congrArg m hn
    rw [map_zpow] at h
    refine ⟨n, h.trans (congrArg (fun x => x ^ n) ?_)⟩
    let R := toricBranchTransverseChangeBasepoint
    let C := toricBranchTransverseMovingMeridian (Fin.rev a)
    change FundamentalGroup.fromPath (mk (((R.trans C).trans R.symm).map f.continuous)) = _
    simp only [R, C, Path.map_trans, Path.map_symm]
  obtain ⟨n, hn⟩ := hPower j
  obtain ⟨m', hm⟩ := hPower l
  rw [hn, hm]
  exact (transported_transverse_moving_meridians_commute (Fin.rev j) (Fin.rev l)).zpow_zpow n m'

/-- The fundamental group of the actual toric branch complement is
commutative at the basepoint of the transverse rectangle. -/
theorem toricBranchGlobalFundamentalGroup_commute
    (g h : FundamentalGroup toricComplexBranchComplement toricBranchGlobalMeridianBasepoint) :
    Commute g h := by
  have hCom := meridianGenerators_isMulCommutative_closure toricBranchGlobalMeridianClass
    toricBranchGlobalMeridianClasses_commute
  rw [toricBranchGlobalMeridianClass_closure_eq_top] at hCom
  letI := hCom
  exact setLike_mul_comm (Subgroup.mem_top g) (Subgroup.mem_top h)

end

end Uniruledness.AbelianCover
