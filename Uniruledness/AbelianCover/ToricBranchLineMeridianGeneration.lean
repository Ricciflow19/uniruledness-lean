import Uniruledness.AbelianCover.LoopFamilyBasepointTransport
import Uniruledness.AbelianCover.ToricBranchLineLocalWinding
import Uniruledness.AbelianCover.ToricBranchLineRectangleWinding

/-!
# The four based rectangular meridians generate the transverse group
-/

namespace Uniruledness.AbelianCover

open Set unitInterval Path.Homotopic.Quotient

noncomputable section

private abbrev X := toricBranchLinePunctured
private abbrev cuts := toricBranchLineRectangleCuts

def toricBranchLineMeridianClass (j : Fin 4) : FundamentalGroup X toricBranchLineMeridianBasepoint :=
  FundamentalGroup.fromPath (mk (toricBranchLineMeridian j))

private theorem rectangle_between_mem_interval (j : Fin 4) {x : ℝ}
    (h₀ : cuts j.castSucc ≤ x) (h₁ : x ≤ cuts j.succ) :
    x ∈ toricBranchLineMeridianInterval j := by
  fin_cases j <;> norm_num [toricBranchLineMeridianInterval, toricBranchLineRectangleCuts] at * <;>
    first | linarith | constructor <;> linarith

private theorem cell_region (j : Fin 4) (t : I) :
    toricBranchLineRectangleCellLoop j t ∈ toricBranchLineMeridianOpen j := by
  obtain ⟨h₀, h₁⟩ := toricBranchLineRectangleCell_real_between j t
  exact Or.inr (rectangle_between_mem_interval j h₀ h₁)

private theorem ref_region (j : Fin 4) (t : I) :
    toricBranchLineMeridianReference j t ∈ toricBranchLineMeridianOpen j := by
  left
  change (toricBranchLineRectPoint (-6 + (t : ℝ) * (cuts j.castSucc - (-6))) (-6)).im < 0
  rw [toricBranchLineRectPoint_im]
  norm_num

theorem toricBranchLineMeridian_stays_in_region (j : Fin 4) (t : I) :
    toricBranchLineMeridian j t ∈ toricBranchLineMeridianOpen j := by
  simp only [toricBranchLineMeridian, Path.trans_apply]
  split_ifs
  · exact ref_region j _
  · exact cell_region j _
  · exact ref_region j (σ _)

def toricBranchLineMeridianRegionBasepoint (j : Fin 4) : toricBranchLineMeridianOpen j :=
  ⟨toricBranchLineMeridianBasepoint, (toricBranchLineMeridianReference j).source ▸ ref_region j 0⟩

private def cellRegionBase (j : Fin 4) : toricBranchLineMeridianOpen j :=
  ⟨toricBranchLineRectangleCellBase j, (toricBranchLineRectangleCellLoop j).source ▸ cell_region j 0⟩

def toricBranchLinePathInMeridianRegion {j : Fin 4} {a b : toricBranchLineMeridianOpen j}
    (p : Path a.val b.val) (hp : ∀ t, p t ∈ toricBranchLineMeridianOpen j) : Path a b where
  toFun t := ⟨p t, hp t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

private def localCellLoop (j : Fin 4) : Path (cellRegionBase j) (cellRegionBase j) :=
  toricBranchLinePathInMeridianRegion (j := j) (a := cellRegionBase j) (b := cellRegionBase j)
    (toricBranchLineRectangleCellLoop j) (cell_region j)

private def localReference (j : Fin 4) : Path (toricBranchLineMeridianRegionBasepoint j) (cellRegionBase j) :=
  toricBranchLinePathInMeridianRegion (j := j) (a := toricBranchLineMeridianRegionBasepoint j) (b := cellRegionBase j)
    (toricBranchLineMeridianReference j) (ref_region j)

private def localWinding (j : Fin 4) :
    FundamentalGroup (toricBranchLineMeridianOpen j) (cellRegionBase j) →* Multiplicative ℤ :=
  toricBranchLineMeridianRegionWinding j (cellRegionBase j)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem localCellLoop_winding_one (j : Fin 4) :
    (localWinding j (FundamentalGroup.fromPath (mk (localCellLoop j)))).toAdd = 1 := by
  obtain ⟨F, hF, hInc⟩ := toricBranchLineRectangleCell_has_argumentLift j (Fin.rev j)
  let p := (localCellLoop j).map (toricBranchLineMeridianDirection j).continuous
  have hLift (t : I) : Complex.exp ((F t : ℂ) * Complex.I) = (p t).val := by
    change _ = (toricBranchLineMeridianDirection j (localCellLoop j t)).val
    rw [toricBranchLineMeridianDirection_val]
    exact hF t
  have h := unitCircleWinding_eq_of_angle_lift p F hLift
  rw [if_pos rfl] at hInc
  rw [hInc, div_self (by positivity)] at h
  exact_mod_cast h

private theorem localCellLoop_generates (j : Fin 4)
    (g : FundamentalGroup (toricBranchLineMeridianOpen j) (cellRegionBase j)) :
    ∃ n : ℤ, g = (FundamentalGroup.fromPath (mk (localCellLoop j))) ^ n :=
  toricBranchLineMeridianRegionWinding_generates j (cellRegionBase j) _ (localCellLoop_winding_one j) g

set_option maxRecDepth 3072 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The four concrete rectangular meridians generate the fundamental group
of the punctured affine line at the common basepoint. -/
theorem toricBranchLineMeridianClass_closure_eq_top :
    Subgroup.closure (range toricBranchLineMeridianClass) = ⊤ := by
  let H := Subgroup.closure (range toricBranchLineMeridianClass)
  have hBase : toricBranchLineMeridianBasepoint.val.im < 0 := by
    change (toricBranchLineRectPoint (-6) (-6)).im < 0
    rw [toricBranchLineRectPoint_im]
    norm_num
  apply top_le_iff.mp
  rw [← toricBranchLineMeridianOpen_loops_generate toricBranchLineMeridianBasepoint hBase]
  apply (Subgroup.closure_le _).mpr
  rintro g ⟨j, p, hp, rfl⟩
  let P := toricBranchLinePathInMeridianRegion (j := j) (a := toricBranchLineMeridianRegionBasepoint j)
    (b := toricBranchLineMeridianRegionBasepoint j) p hp
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (localReference j).symm
  let x := FundamentalGroup.fromPath (mk P)
  obtain ⟨n, hn⟩ := localCellLoop_generates j (e.symm x)
  let incl : C(toricBranchLineMeridianOpen j, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f := FundamentalGroup.map incl (toricBranchLineMeridianRegionBasepoint j)
  have hx : x = (e (FundamentalGroup.fromPath (mk (localCellLoop j)))) ^ n := by
    calc
      x = e (e.symm x) := (e.apply_symm_apply x).symm
      _ = _ := by rw [hn, map_zpow]
  have hE : f (e (FundamentalGroup.fromPath (mk (localCellLoop j)))) = toricBranchLineMeridianClass j := by
    change f (FundamentalGroup.fundamentalGroupMulEquivOfPath (localReference j).symm
      (FundamentalGroup.fromPath (mk (localCellLoop j)))) = _
    rw [fundamentalGroup_conjugate_fromPath]
    apply congrArg FundamentalGroup.fromPath
    apply congrArg mk
    apply DFunLike.ext
    intro t
    change (((localReference j).trans (localCellLoop j)).trans (localReference j).symm t).val =
      toricBranchLineMeridian j t
    simp only [toricBranchLineMeridian, Path.trans_apply]
    split_ifs <;> rfl
  have hImage := congrArg f hx
  change FundamentalGroup.fromPath (mk p) = _ at hImage
  rw [map_zpow, hE] at hImage
  rw [hImage]
  exact H.zpow_mem (Subgroup.subset_closure ⟨j, rfl⟩) n

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In a meridian region any local circle with winding one generates
the corresponding rectangular meridian after transportation to the
common basepoint. -/
theorem toricBranchLineMeridianClass_eq_zpow_of_local_winding_one (j : Fin 4)
    {o : toricBranchLineMeridianOpen j} (p : Path o o) (r : Path (toricBranchLineMeridianRegionBasepoint j) o)
    (hp : (toricBranchLineMeridianRegionWinding j o (FundamentalGroup.fromPath (mk p))).toAdd = 1) :
    ∃ n : ℤ, toricBranchLineMeridianClass j =
      (FundamentalGroup.fromPath (mk (((r.trans p).trans r.symm).map
        (continuous_subtype_val : Continuous (Subtype.val : toricBranchLineMeridianOpen j → X))))) ^ n := by
  let b := toricBranchLineMeridianRegionBasepoint j
  let P := toricBranchLinePathInMeridianRegion (j := j) (a := b) (b := b)
    (toricBranchLineMeridian j) (toricBranchLineMeridian_stays_in_region j)
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath r.symm
  let u := FundamentalGroup.fromPath (mk P)
  let v := FundamentalGroup.fromPath (mk p)
  obtain ⟨n, hn⟩ := toricBranchLineMeridianRegionWinding_generates j o v hp (e.symm u)
  have h := congrArg e hn
  rw [e.apply_symm_apply, map_zpow] at h
  let incl : C(toricBranchLineMeridianOpen j, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let m := FundamentalGroup.map incl b
  have hMap := congrArg m h
  change toricBranchLineMeridianClass j = _ at hMap
  rw [map_zpow] at hMap
  change toricBranchLineMeridianClass j =
    (m (FundamentalGroup.fundamentalGroupMulEquivOfPath r.symm (FundamentalGroup.fromPath (mk p)))) ^ n at hMap
  rw [fundamentalGroup_conjugate_fromPath] at hMap
  exact ⟨n, hMap⟩

end

end Uniruledness.AbelianCover
