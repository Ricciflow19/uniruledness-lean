import Mathlib.Topology.CompactOpen
import Uniruledness.AbelianCover.LoopFamilyBasepointTransport
import Uniruledness.AbelianCover.ToricBranchMovingMeridians

/-!
# Transporting each isolated meridian along real parameters
-/

namespace Uniruledness.AbelianCover

open unitInterval

noncomputable section

private abbrev X := ToricBranchArrangementRealComplement
private abbrev sectionPoint := toricBranchMovingMeridianSection

private def circleBase (i : Fin 4) (p : ToricBranchMeridianParameters i) : X :=
  toricBranchMovingMeridianCircle i (p, 0)

def toricBranchMovingMeridianCirclePath (i : Fin 4) (p : ToricBranchMeridianParameters i) :
    Path (circleBase i p) (circleBase i p) where
  toFun t := toricBranchMovingMeridianCircle i (p, t)
  continuous_toFun := (toricBranchMovingMeridianCircle i).continuous.comp (continuous_const.prodMk continuous_id)
  source' := rfl
  target' := (toricBranchMovingMeridianCircle_endpoints i p).symm

def toricBranchMovingMeridianReferencePath (i : Fin 4) (p : ToricBranchMeridianParameters i) :
    Path (sectionPoint p.val.1) (circleBase i p) where
  toFun t := toricBranchMovingMeridianReference i (p, t)
  continuous_toFun := (toricBranchMovingMeridianReference i).continuous.comp (continuous_const.prodMk continuous_id)
  source' := (toricBranchMovingMeridianReference_endpoints i p).1
  target' := (toricBranchMovingMeridianReference_endpoints i p).2

def toricBranchMovingMeridian (i : Fin 4) (p : ToricBranchMeridianParameters i) :
    Path (sectionPoint p.val.1) (sectionPoint p.val.1) :=
  ((toricBranchMovingMeridianReferencePath i p).trans (toricBranchMovingMeridianCirclePath i p)).trans
    (toricBranchMovingMeridianReferencePath i p).symm

def toricBranchMovingMeridianBasePath (i : Fin 4) {a b : ToricBranchMeridianParameters i}
    (p : Path a b) : Path (sectionPoint (p 0).val.1) (sectionPoint (p 1).val.1) where
  toFun t := sectionPoint (p t).val.1
  continuous_toFun := sectionPoint.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp p.continuous))
  source' := rfl
  target' := rfl

private def jointFamilyPath (F : C(I × I, X)) {a b : C(I, X)}
    (h₀ : ∀ t, F (t, 0) = a t) (h₁ : ∀ t, F (t, 1) = b t) : Path a b where
  toFun := (F.comp ⟨Prod.swap, continuous_swap⟩).curry
  continuous_toFun := (F.comp ⟨Prod.swap, continuous_swap⟩).curry.continuous
  source' := DFunLike.ext _ _ h₀
  target' := DFunLike.ext _ _ h₁

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- An isolated meridian retains its class along a path of parameters
after it is transported along the common basepoint section. -/
theorem toricBranchMovingMeridian_along_parameter_path (i : Fin 4)
    {a b : ToricBranchMeridianParameters i} (p : Path a b) :
    (((toricBranchMovingMeridianBasePath i p).trans (toricBranchMovingMeridian i (p 1))).trans
      (toricBranchMovingMeridianBasePath i p).symm).Homotopic (toricBranchMovingMeridian i (p 0)) := by
  let param : C(I × I, ToricBranchMeridianParameters i × I) :=
    ⟨fun q => (p q.1, q.2), (p.continuous.comp continuous_fst).prodMk continuous_snd⟩
  let S : C(I, X) := (toricBranchMovingMeridianBasePath i p).toContinuousMap
  let A : C(I, X) := ⟨fun t => circleBase i (p t), (toricBranchMovingMeridianCircle i).continuous.comp
    (p.continuous.prodMk continuous_const)⟩
  let R := jointFamilyPath ((toricBranchMovingMeridianReference i).comp param) (a := S) (b := A)
    (fun t => (toricBranchMovingMeridianReference_endpoints i (p t)).1)
    (fun t => (toricBranchMovingMeridianReference_endpoints i (p t)).2)
  let C := jointFamilyPath ((toricBranchMovingMeridianCircle i).comp param) (a := A) (b := A)
    (fun _ => rfl) (fun t => (toricBranchMovingMeridianCircle_endpoints i (p t)).symm)
  let M := (R.trans C).trans R.symm
  let F := M.toContinuousMap.uncurry.comp (⟨Prod.swap, continuous_swap⟩ : C(I × I, I × I))
  have hSide (v t : I) : F (v, t) = toricBranchMovingMeridian i (p v) t := by
    change (M t) v = toricBranchMovingMeridian i (p v) t
    simp only [M, toricBranchMovingMeridian, Path.trans_apply]
    split_ifs <;> rfl
  refine loopFamily_basepoint_conjugation_homotopic F _ _ (toricBranchMovingMeridianBasePath i p)
    (hSide 0) (hSide 1) ?_ ?_
  · intro t
    exact DFunLike.congr_fun M.source t
  · intro t
    exact DFunLike.congr_fun M.target t

end

end Uniruledness.AbelianCover
