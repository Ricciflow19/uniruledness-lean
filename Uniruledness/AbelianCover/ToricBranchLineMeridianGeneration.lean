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

private theorem bottom_ne_zero : (-6 : ℝ) ≠ 0 := by norm_num

def toricBranchLineMeridianBasepoint : X :=
  toricBranchLineRectangleHorizontalPoint (-6) bottom_ne_zero (-6)

def toricBranchLineMeridianReference (j : Fin 4) :
    Path toricBranchLineMeridianBasepoint (toricBranchLineRectangleCellBase j) :=
  toricBranchLineRectangleHorizontal (-6) bottom_ne_zero (-6) (cuts j.castSucc)

/-- A rectangular meridian carried to the common bottom-left basepoint. -/
def toricBranchLineMeridian (j : Fin 4) : Path toricBranchLineMeridianBasepoint toricBranchLineMeridianBasepoint :=
  ((toricBranchLineMeridianReference j).trans (toricBranchLineRectangleCellLoop j)).trans
    (toricBranchLineMeridianReference j).symm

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
  change (toricBranchLineRectPoint _ (-6)).im < 0
  rw [toricBranchLineRectPoint_im]
  norm_num

private def commonRegionBase (j : Fin 4) : toricBranchLineMeridianOpen j :=
  ⟨toricBranchLineMeridianBasepoint, (toricBranchLineMeridianReference j).source ▸ ref_region j 0⟩

private def cellRegionBase (j : Fin 4) : toricBranchLineMeridianOpen j :=
  ⟨toricBranchLineRectangleCellBase j, (toricBranchLineRectangleCellLoop j).source ▸ cell_region j 0⟩

private def pathInMeridianRegion {j : Fin 4} {a b : toricBranchLineMeridianOpen j}
    (p : Path a.val b.val) (hp : ∀ t, p t ∈ toricBranchLineMeridianOpen j) : Path a b where
  toFun t := ⟨p t, hp t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

private def localCellLoop (j : Fin 4) : Path (cellRegionBase j) (cellRegionBase j) :=
  pathInMeridianRegion (j := j) (a := cellRegionBase j) (b := cellRegionBase j)
    (toricBranchLineRectangleCellLoop j) (cell_region j)

private def localReference (j : Fin 4) : Path (commonRegionBase j) (cellRegionBase j) :=
  pathInMeridianRegion (j := j) (a := commonRegionBase j) (b := cellRegionBase j)
    (toricBranchLineMeridianReference j) (ref_region j)

private def localWinding (j : Fin 4) :
    FundamentalGroup (toricBranchLineMeridianOpen j) (cellRegionBase j) →* Multiplicative ℤ :=
  (unitCircleWinding (toricBranchLineMeridianDirection j (cellRegionBase j))).toMonoidHom.comp
    (FundamentalGroup.map (toricBranchLineMeridianDirection j) (cellRegionBase j))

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
    ∃ n : ℤ, g = (FundamentalGroup.fromPath (mk (localCellLoop j))) ^ n := by
  let C := FundamentalGroup.fromPath (mk (localCellLoop j))
  let f := localWinding j
  let n := (f g).toAdd
  have hf : Function.Injective f :=
    (unitCircleWinding _).injective.comp
      (toricBranchLineMeridianDirection_fundamentalGroup_injective j (cellRegionBase j))
  refine ⟨n, hf ?_⟩
  have h : (f (C ^ n)).toAdd = (f g).toAdd := by
    rw [map_zpow, Multiplicative.toAdd_zpow, localCellLoop_winding_one]
    simp [n, zsmul_eq_mul]
  simpa only [Multiplicative.ofAdd_toAdd] using congrArg Multiplicative.ofAdd h.symm

private theorem fundamentalGroup_conjugate_fromPath {Y : Type*} [TopologicalSpace Y]
    {o x : Y} (r : Path o x) (p : Path x x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath r.symm (FundamentalGroup.fromPath (mk p)) =
      FundamentalGroup.fromPath (mk ((r.trans p).trans r.symm)) := by
  change FundamentalGroup.fromPath (((mk r.symm).symm.trans (mk p)).trans (mk r.symm)) = _
  rw [← mk_symm, Path.symm_symm, mk_trans, mk_trans]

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
  apply Subgroup.closure_le.mpr
  rintro g ⟨j, p, hp, rfl⟩
  let P := pathInMeridianRegion (j := j) (a := commonRegionBase j) (b := commonRegionBase j) p hp
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (localReference j).symm
  let x := FundamentalGroup.fromPath (mk P)
  obtain ⟨n, hn⟩ := localCellLoop_generates j (e.symm x)
  let incl : C(toricBranchLineMeridianOpen j, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f := FundamentalGroup.map incl (commonRegionBase j)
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
    exact DFunLike.ext _ _ (fun _ => rfl)
  have hImage := congrArg f hx
  change FundamentalGroup.fromPath (mk p) = _ at hImage
  rw [map_zpow, hE] at hImage
  rw [hImage]
  exact H.zpow_mem (Subgroup.subset_closure ⟨j, rfl⟩) n

end

end Uniruledness.AbelianCover
