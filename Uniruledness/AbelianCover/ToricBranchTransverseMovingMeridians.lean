import Uniruledness.AbelianCover.ToricBranchLineMeridianCover
import Uniruledness.AbelianCover.ToricBranchMovingMeridianTransport

/-!
# The moving meridians in the original transverse fiber
-/

namespace Uniruledness.AbelianCover

open unitInterval

noncomputable section

private abbrev X := toricBranchLinePunctured

theorem toricBranchArrangementRealPuncture_transverse (i : Fin 4) :
    (toricBranchArrangementRealPuncture i 0 : ℂ) = -toricBranchLineOffsets i := by
  fin_cases i <;> norm_num [toricBranchArrangementRealPuncture, toricBranchArrangementSlope,
    toricBranchArrangementOffset, toricBranchLineOffsets]

set_option maxHeartbeats 9000000 in
/-- An isolated circle of radius one eighth about each puncture of the
original real transverse fiber. -/
def toricBranchTransverseMovingParameters (i : Fin 4) : ToricBranchMeridianParameters i :=
  ⟨(0, 1 / 8), by
    constructor
    · norm_num
    · intro k hk
      fin_cases i <;> fin_cases k <;> norm_num at hk <;>
        norm_num [toricBranchArrangementRealPuncture, toricBranchArrangementSlope, toricBranchArrangementOffset]⟩

private def transverseLinePoint (z : ToricBranchArrangementRealComplement) (hz : z.val.1 = 0) : X :=
  ⟨z.val.2, fun i => by
    simpa only [hz, toricBranchArrangementRealPuncture_transverse] using z.property i⟩

private theorem transverseLinePoint_map (z : ToricBranchArrangementRealComplement) (hz : z.val.1 = 0) :
    toricBranchLinePuncturedMap (transverseLinePoint z hz) = toricBranchArrangementRealComplementMap z := by
  apply Subtype.ext
  change toricComplexVertexMap 2 ![0, 1, z.val.2] = toricComplexVertexMap 2 ![(z.val.1 : ℂ), 1, z.val.2]
  rw [hz, Complex.ofReal_zero]

def toricBranchTransverseMovingBasepoint : X :=
  transverseLinePoint (toricBranchMovingMeridianSection 0) rfl

def toricBranchTransverseMovingCircleBase (i : Fin 4) : X :=
  transverseLinePoint (toricBranchMovingMeridianCircle i (toricBranchTransverseMovingParameters i, 0)) rfl

def toricBranchTransverseMovingCircle (i : Fin 4) :
    Path (toricBranchTransverseMovingCircleBase i) (toricBranchTransverseMovingCircleBase i) where
  toFun t := transverseLinePoint (toricBranchMovingMeridianCircle i (toricBranchTransverseMovingParameters i, t)) rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_snd.comp (continuous_subtype_val.comp
      ((toricBranchMovingMeridianCircle i).continuous.comp (continuous_const.prodMk continuous_id)))
  source' := rfl
  target' := Subtype.ext (congrArg (fun z : ToricBranchArrangementRealComplement => z.val.2)
    (toricBranchMovingMeridianCircle_endpoints i (toricBranchTransverseMovingParameters i)).symm)

def toricBranchTransverseMovingReference (i : Fin 4) :
    Path toricBranchTransverseMovingBasepoint (toricBranchTransverseMovingCircleBase i) where
  toFun t := transverseLinePoint (toricBranchMovingMeridianReference i (toricBranchTransverseMovingParameters i, t)) rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_snd.comp (continuous_subtype_val.comp
      ((toricBranchMovingMeridianReference i).continuous.comp (continuous_const.prodMk continuous_id)))
  source' := Subtype.ext (congrArg (fun z : ToricBranchArrangementRealComplement => z.val.2)
    (toricBranchMovingMeridianReference_endpoints i (toricBranchTransverseMovingParameters i)).1)
  target' := Subtype.ext (congrArg (fun z : ToricBranchArrangementRealComplement => z.val.2)
    (toricBranchMovingMeridianReference_endpoints i (toricBranchTransverseMovingParameters i)).2)

def toricBranchTransverseMovingMeridian (i : Fin 4) :
    Path toricBranchTransverseMovingBasepoint toricBranchTransverseMovingBasepoint :=
  ((toricBranchTransverseMovingReference i).trans (toricBranchTransverseMovingCircle i)).trans
    (toricBranchTransverseMovingReference i).symm

theorem toricBranchTransverseMovingReference_below (i : Fin 4) (t : I) :
    (toricBranchTransverseMovingReference i t).val.im < 0 :=
  toricBranchMovingMeridianReference_stays_below i (toricBranchTransverseMovingParameters i) t

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
/-- The moving circle of a branch in the transverse fiber lies in the
same meridian region as the rectangle around that branch. -/
theorem toricBranchTransverseMovingCircle_in_region (i : Fin 4) (t : I) :
    toricBranchTransverseMovingCircle i t ∈ toricBranchLineMeridianOpen (Fin.rev i) := by
  let p := toricBranchTransverseMovingParameters i
  let z := (toricBranchTransverseMovingCircle i t).val
  have hr := toricBranchMovingMeridianCircle_branchValue_radius i p t
  change ‖z - (toricBranchArrangementRealPuncture i 0 : ℂ)‖ = 1 / 8 at hr
  rw [toricBranchArrangementRealPuncture_transverse, sub_neg_eq_add] at hr
  have hRe := Complex.abs_re_le_norm (z + toricBranchLineOffsets i)
  rw [hr, Complex.add_re] at hRe
  have hBounds := abs_le.mp hRe
  right
  change z.re ∈ toricBranchLineMeridianInterval (Fin.rev i)
  fin_cases i <;> norm_num [toricBranchLineMeridianInterval, toricBranchLineOffsets, Fin.rev] at * <;>
    first | linarith [hBounds.1, hBounds.2] | constructor <;> linarith [hBounds.1, hBounds.2]

theorem toricBranchTransverseMovingMeridian_map (i : Fin 4) :
    (toricBranchTransverseMovingMeridian i).map toricBranchLinePuncturedMap.continuous =
      (toricBranchMovingMeridian i (toricBranchTransverseMovingParameters i)).map
        toricBranchArrangementRealComplementMap.continuous := by
  apply DFunLike.ext
  intro t
  change toricBranchLinePuncturedMap (toricBranchTransverseMovingMeridian i t) =
    toricBranchArrangementRealComplementMap (toricBranchMovingMeridian i (toricBranchTransverseMovingParameters i) t)
  simp only [toricBranchTransverseMovingMeridian, toricBranchMovingMeridian, Path.trans_apply]
  split_ifs <;> exact transverseLinePoint_map _ rfl

end

end Uniruledness.AbelianCover
