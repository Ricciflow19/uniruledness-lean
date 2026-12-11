import Uniruledness.AbelianCover.LoopFamilyBasepointTransport
import Uniruledness.AbelianCover.ToricBranchLineBoundaryRelation
import Uniruledness.AbelianCover.ToricBranchLineMeridianGeneration
import Uniruledness.AbelianCover.ToricBranchTransverseFiberFundamentalGroup

/-!
# The four global meridian generators
-/

namespace Uniruledness.AbelianCover

open Set Path.Homotopic.Quotient

noncomputable section

private abbrev X := toricBranchLinePunctured
private abbrev D := toricComplexBranchComplement

private theorem toricBranchLinePunctured_pathConnected : PathConnectedSpace X := by
  let S : Set ℂ := range (fun i : Fin 4 => -toricBranchLineOffsets i)
  have hFinite : S.Finite := finite_range _
  have hRank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hSet : {z : ℂ | ∀ i, z ≠ -toricBranchLineOffsets i} = Sᶜ := by
    ext z
    simp [S, eq_comm]
  change PathConnectedSpace ↥{z : ℂ | ∀ i, z ≠ -toricBranchLineOffsets i}
  rw [hSet]
  exact isPathConnected_iff_pathConnectedSpace.mp (hFinite.countable.isPathConnected_compl_of_one_lt_rank hRank)

def toricBranchGlobalMeridianBasepoint : D :=
  toricBranchLinePuncturedMap toricBranchLineMeridianBasepoint

def toricBranchGlobalMeridianClass (j : Fin 4) :
    FundamentalGroup D toricBranchGlobalMeridianBasepoint :=
  FundamentalGroup.map toricBranchLinePuncturedMap toricBranchLineMeridianBasepoint
    (toricBranchLineMeridianClass j)

/-- The four meridians of the transverse line generate the fundamental
group of the global toric branch complement. -/
theorem toricBranchGlobalMeridianClass_closure_eq_top :
    Subgroup.closure (range toricBranchGlobalMeridianClass) = ⊤ := by
  letI : PathConnectedSpace X := toricBranchLinePunctured_pathConnected
  let f := FundamentalGroup.map toricBranchLinePuncturedMap toricBranchLineMeridianBasepoint
  let p : Path toricBranchLineSectionBasepoint toricBranchLineMeridianBasepoint :=
    PathConnectedSpace.somePath _ _
  have hf : Function.Surjective f := fundamentalGroup_map_surjective_along_path
    toricBranchLinePuncturedMap p toricBranchLinePuncturedMap_fundamentalGroup_surjective
  let H := Subgroup.closure (range toricBranchGlobalMeridianClass)
  have hH : Subgroup.closure (range toricBranchLineMeridianClass) ≤ H.comap f := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j, rfl⟩
    exact Subgroup.subset_closure ⟨j, rfl⟩
  rw [toricBranchLineMeridianClass_closure_eq_top] at hH
  apply top_le_iff.mp
  intro g _
  obtain ⟨u, rfl⟩ := hf g
  exact hH (Subgroup.mem_top u)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The four actual global meridians satisfy the ordered diagonal relation. -/
theorem toricBranchGlobalMeridianClass_ordered_product_eq_one :
    toricBranchGlobalMeridianClass 0 * toricBranchGlobalMeridianClass 1 *
      toricBranchGlobalMeridianClass 2 * toricBranchGlobalMeridianClass 3 = 1 := by
  classical
  letI : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp
    toricComplexBranchComplement_isOpen_isPathConnected.2
  let o := toricBranchGlobalMeridianBasepoint
  let G := FundamentalGroup D o
  let r (x : D) : Path.Homotopic.Quotient o x :=
    if hx : x = o then (Path.Homotopic.Quotient.refl o).cast rfl hx
    else mk (PathConnectedSpace.somePath o x)
  have hR : r o = Path.Homotopic.Quotient.refl o := by simp [r]
  let l (j : Fin 4) := MulOpposite.op (fundamentalGroupPathLabel (MonoidHom.id G) r
    (mk ((toricBranchLineMeridian j).map toricBranchLinePuncturedMap.continuous)))
  have h : l 0 * l 1 * l 2 * l 3 = 1 :=
    toricBranchLine_based_meridian_product_relation (MonoidHom.id G) r
  have hL (j : Fin 4) : l j = MulOpposite.op (MulOpposite.op (toricBranchGlobalMeridianClass j)) := by
    let p : Path.Homotopic.Quotient o o := mk ((toricBranchLineMeridian j).map toricBranchLinePuncturedMap.continuous)
    let R := Path.Homotopic.Quotient.refl o
    have hRefl : (Path.Homotopic.Quotient.refl o).symm = Path.Homotopic.Quotient.refl o := by
      rw [← mk_refl, ← mk_symm, Path.refl_symm]
    have hP : (R.trans p).trans R.symm = p := by
      change ((Path.Homotopic.Quotient.refl o).trans p).trans (Path.Homotopic.Quotient.refl o).symm = p
      rw [refl_trans, hRefl, trans_refl p]
    change MulOpposite.op (MulOpposite.op ((MonoidHom.id G) (FundamentalGroup.fromPath
      (((r o).trans p).trans (r o).symm)))) = _
    rw [hR, hP] <;> rfl
  rw [hL, hL, hL, hL] at h
  have h' := congrArg (fun x : (Gᵐᵒᵖ)ᵐᵒᵖ => x.unop.unop) h
  simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_one] using h'

end

end Uniruledness.AbelianCover
