import Mathlib.Algebra.Group.TypeTags.Basic
import Uniruledness.AbelianCover.FundamentalGroupProductModels
import Uniruledness.AbelianCover.PuncturedComplexDiskAngleLift
import Uniruledness.AbelianCover.PuncturedStarConvexRegion
import Uniruledness.AbelianCover.ToricBranchLineMeridianCover

/-!
# A winding coordinate on each meridian region
-/

namespace Uniruledness.AbelianCover

open Set

noncomputable section

private abbrev X := toricBranchLinePunctured

private def meridianCenter (j : Fin 4) : ℂ := -toricBranchLineOffsets (Fin.rev j)
private def centeredRegion (j : Fin 4) : Set ℂ :=
  (fun z => z + meridianCenter j) ⁻¹' toricBranchLineMeridianRegion j

private theorem centeredRegion_starConvex (j : Fin 4) : StarConvex ℝ (0 : ℂ) (centeredRegion j) := by
  intro z hz a b ha hb hab
  let c := meridianCenter j
  have hEq : (a • (0 : ℂ) + b • z) + c = a • c + b • (z + c) := by
    calc
      _ = b • z + (a + b) • c := by rw [smul_zero, zero_add, hab, one_smul]
      _ = _ := by rw [add_smul, smul_add]; abel
  change (a • (0 : ℂ) + b • z) + c ∈ toricBranchLineMeridianRegion j
  rw [hEq]
  exact toricBranchLineMeridianRegion_starConvex j hz ha hb hab

private theorem centeredRegion_has_closedBall (j : Fin 4) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall (0 : ℂ) ρ ⊆ centeredRegion j := by
  have hOpen : IsOpen (centeredRegion j) := (toricBranchLineMeridianRegion_isOpen j).preimage
    (continuous_id.add continuous_const)
  have hZero : (0 : ℂ) ∈ centeredRegion j := by
    change 0 + meridianCenter j ∈ toricBranchLineMeridianRegion j
    rw [zero_add]
    exact (toricBranchLineMeridianRegion_contains_branch_iff j _).mpr rfl
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff_ball.mp (hOpen.eventually_mem hZero)
  refine ⟨r / 2, by positivity, fun w hw => hBall w ?_⟩
  exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt (by linarith))

private def meridianRegionCenterHomeomorph (j : Fin 4) :
    toricBranchLineMeridianOpen j ≃ₜ puncturedStarRegion (centeredRegion j) where
  toFun w := ⟨w.val.val - meridianCenter j, by
    constructor
    · change w.val.val - meridianCenter j + meridianCenter j ∈ toricBranchLineMeridianRegion j
      rw [sub_add_cancel]
      exact w.property
    · exact fun h => w.val.property (Fin.rev j) (sub_eq_zero.mp (mem_singleton_iff.mp h))⟩
  invFun w := ⟨⟨w.val + meridianCenter j, fun i h => by
      have hi : -toricBranchLineOffsets i ∈ toricBranchLineMeridianRegion j := h ▸ w.property.1
      have he := (toricBranchLineMeridianRegion_contains_branch_iff j i).mp hi
      subst i
      exact w.property.2 (mem_singleton_iff.mpr (add_right_cancel (h.trans (zero_add _).symm)))⟩,
      w.property.1⟩
  left_inv w := Subtype.ext (Subtype.ext (sub_add_cancel w.val.val (meridianCenter j)))
  right_inv w := Subtype.ext (add_sub_cancel_right w.val (meridianCenter j))
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.add continuous_const).subtype_mk _).subtype_mk _

/-- The unit direction from the unique puncture in a meridian region. -/
def toricBranchLineMeridianDirection (j : Fin 4) : C(toricBranchLineMeridianOpen j, Circle) :=
  let e := meridianRegionCenterHomeomorph j
  (puncturedStarDirection (centeredRegion j)).comp ⟨e, e.continuous⟩

theorem toricBranchLineMeridianDirection_val (j : Fin 4) (z : toricBranchLineMeridianOpen j) :
    (toricBranchLineMeridianDirection j z).val =
      (z.val.val + toricBranchLineOffsets (Fin.rev j)) /
        (‖z.val.val + toricBranchLineOffsets (Fin.rev j)‖ : ℂ) := by
  change (z.val.val - meridianCenter j) / (‖z.val.val - meridianCenter j‖ : ℂ) = _
  rw [meridianCenter, sub_neg_eq_add]

set_option maxHeartbeats 9000000 in
/-- Two loops in a single meridian region with the same winding class
are homotopic within that region. -/
theorem toricBranchLineMeridianDirection_fundamentalGroup_injective (j : Fin 4)
    (o : toricBranchLineMeridianOpen j) :
    Function.Injective (FundamentalGroup.map (toricBranchLineMeridianDirection j) o) := by
  let e := meridianRegionCenterHomeomorph j
  let f := puncturedStarDirection (centeredRegion j)
  obtain ⟨ρ, hρ, hBall⟩ := centeredRegion_has_closedBall j
  have hF := puncturedStarDirection_fundamentalGroup_injective (centeredRegion_starConvex j) ρ hρ hBall (e o)
  let E := fundamentalGroupHomeomorphEquiv e o
  intro g h hgh
  apply E.injective
  apply hF
  have hComp (p : FundamentalGroup (toricBranchLineMeridianOpen j) o) :
      FundamentalGroup.map f (e o) (E p) = FundamentalGroup.map (toricBranchLineMeridianDirection j) o p := by
    let e' : C(toricBranchLineMeridianOpen j, puncturedStarRegion (centeredRegion j)) := ⟨e, e.continuous⟩
    change FundamentalGroup.fromPath (((FundamentalGroup.toPath p).map e').map f) =
      FundamentalGroup.fromPath ((FundamentalGroup.toPath p).map (f.comp e'))
    exact congrArg FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.map_comp (p := FundamentalGroup.toPath p) (f := e') (g := f)).symm
  rw [hComp, hComp]
  exact hgh

def toricBranchLineMeridianRegionWinding (j : Fin 4) (o : toricBranchLineMeridianOpen j) :
    FundamentalGroup (toricBranchLineMeridianOpen j) o →* Multiplicative ℤ :=
  (unitCircleWinding (toricBranchLineMeridianDirection j o)).toMonoidHom.comp
    (FundamentalGroup.map (toricBranchLineMeridianDirection j) o)

/-- Any loop with winding one generates the fundamental group
of its meridian region at that basepoint. -/
theorem toricBranchLineMeridianRegionWinding_generates (j : Fin 4) (o : toricBranchLineMeridianOpen j)
    (meridian : FundamentalGroup (toricBranchLineMeridianOpen j) o)
    (hMeridian : (toricBranchLineMeridianRegionWinding j o meridian).toAdd = 1)
    (g : FundamentalGroup (toricBranchLineMeridianOpen j) o) : ∃ n : ℤ, g = meridian ^ n := by
  let f := toricBranchLineMeridianRegionWinding j o
  let n := (f g).toAdd
  have hf : Function.Injective f :=
    (unitCircleWinding _).injective.comp (toricBranchLineMeridianDirection_fundamentalGroup_injective j o)
  refine ⟨n, hf ?_⟩
  have h : (f (meridian ^ n)).toAdd = (f g).toAdd := by
    rw [map_zpow, toAdd_zpow]
    change n • (toricBranchLineMeridianRegionWinding j o meridian).toAdd = (f g).toAdd
    rw [hMeridian]
    simp [n, zsmul_eq_mul]
  simpa only [ofAdd_toAdd] using congrArg Multiplicative.ofAdd h.symm

end

end Uniruledness.AbelianCover
