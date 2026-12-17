import Uniruledness.AbelianCover.NormalizationComplexDeckCovering
import Uniruledness.AbelianCover.NormalizationRectangleMeridianLift

/-!
# Actual monodromy of a transported rectangular meridian
-/

namespace Uniruledness.AbelianCover

open Set unitInterval Path.Homotopic.Quotient

noncomputable section

private abbrev Y := NormalizationUnramifiedComplexPoints
private abbrev X := ToricUnramifiedComplexPoints
private abbrev f := normalizationUnramifiedComplexProjection
private abbrev cov := normalizationUnramifiedComplexProjection_isCoveringMap

def normalizationUnramifiedLiftPath {a b : X} (p : Path a b) (x : Y) (hx : f x = a) :
    Path x (cov.liftPath p x (p.source.trans hx.symm) 1) where
  toFun := cov.liftPath p x (p.source.trans hx.symm)
  continuous_toFun := (cov.liftPath p x (p.source.trans hx.symm)).continuous
  source' := cov.liftPath_zero p x (p.source.trans hx.symm)
  target' := rfl

theorem normalizationUnramifiedLiftPath_project {a b : X} (p : Path a b) (x : Y) (hx : f x = a) (t : I) :
    f (normalizationUnramifiedLiftPath p x hx t) = p t :=
  congrFun (cov.liftPath_lifts p x (p.source.trans hx.symm)) t

set_option maxRecDepth 3072 in
set_option maxHeartbeats 25000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transporting a rectangular meridian to any basepoint preserves the
deck action of its own branch label. -/
theorem normalizationRectangleMeridian_monodromy_of_reference (j : Fin 4) {o : X}
    (r : Path o (toricBranchLinePuncturedMap (toricBranchLineRectangleCellBase j))) (u : f ⁻¹' {o}) :
    normalizationUnramifiedComplexMonodromyHom o u
      (FundamentalGroup.fromPath (mk ((r.trans ((toricBranchLineRectangleCellLoop j).map
        toricBranchLinePuncturedMap.continuous)).trans r.symm))) =
      MulOpposite.op (normalizationComplexBranchMultiplier (Fin.rev j) normalizationPositiveCubeRoot) := by
  let g := normalizationComplexBranchMultiplier (Fin.rev j) normalizationPositiveCubeRoot
  let C := (toricBranchLineRectangleCellLoop j).map toricBranchLinePuncturedMap.continuous
  let L := normalizationUnramifiedLiftPath r u.val u.property
  let v := L 1
  have hv : f v = toricBranchLinePuncturedMap (toricBranchLineRectangleCellBase j) :=
    (normalizationUnramifiedLiftPath_project r u.val u.property 1).trans r.target
  let P := normalizationUnramifiedLiftPath C v hv
  let w := P 1
  have hπ (t : I) : normalizationComplexProjection (P t).val =
      toricComplexVertexMap 2 ![0, 1, (toricBranchLineRectangleCellLoop j t).val] :=
    congrArg Subtype.val (normalizationUnramifiedLiftPath_project C v hv t)
  have hw : w = g • v := normalizationRectangleMeridianLift_endpoint_eq_smul j P hπ
  let T : Path w (g • u.val) := (L.symm.map (continuous_const_smul g)).cast hw rfl
  have hT (t : I) : f (T t) = r.symm t := by
    change f (g • L (σ t)) = r (σ t)
    have h : f (g • L (σ t)) = f (L (σ t)) :=
      Subtype.ext (normalizationComplexDeck_proj g (L (σ t)).val)
    exact h.trans (normalizationUnramifiedLiftPath_project r u.val u.property (σ t))
  let K : Path u.val (g • u.val) := (L.trans P).trans T
  have hK : f ∘ K.toContinuousMap = (r.trans C).trans r.symm := by
    funext t
    change f (K t) = ((r.trans C).trans r.symm) t
    simp only [K, Path.trans_apply]
    split_ifs
    · exact normalizationUnramifiedLiftPath_project r u.val u.property _
    · exact normalizationUnramifiedLiftPath_project C v hv _
    · exact hT _
  let cover := normalizationUnramifiedComplexProjection_isQuotientCoveringMap
  exact cover.fundamentalGroupToMulOpposite_apply_mk_eq hK K.source K.target

end

end Uniruledness.AbelianCover
