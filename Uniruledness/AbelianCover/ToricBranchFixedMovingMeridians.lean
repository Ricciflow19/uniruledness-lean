import Uniruledness.AbelianCover.ToricBranchLowerReferencePaths
import Uniruledness.AbelianCover.ToricBranchMeridianChambers
import Uniruledness.AbelianCover.ToricBranchMovingMeridianTransport

/-!
# Moving meridian classes at a common fixed basepoint
-/

namespace Uniruledness.AbelianCover

open unitInterval Path.Homotopic.Quotient

noncomputable section

private abbrev g := toricBranchArrangementRealComplementMap
private abbrev s := toricBranchMovingMeridianSection

private theorem section_below (x : ℝ) : (s x).val.2.im < 0 := by
  change (-Complex.I).im < 0
  simp

def toricBranchSectionReference (x y : ℝ) : Path (s x) (s y) :=
  toricBranchLowerStraightPath (section_below x) (section_below y)

theorem toricBranchSectionReference_below (x y : ℝ) (t : I) :
    (toricBranchSectionReference x y t).val.2.im < 0 :=
  toricBranchLowerStraightPath_stays_below (section_below x) (section_below y) t

private def fixedReference (x : ℝ) : Path (s 0) (s x) :=
  toricBranchSectionReference 0 x

private theorem fixedReference_below (x : ℝ) (t : I) : (fixedReference x t).val.2.im < 0 :=
  toricBranchSectionReference_below 0 x t

/-- The common point below all punctures in the transverse real fiber. -/
def toricBranchFixedMovingMeridianBasepoint : toricComplexBranchComplement := g (s 0)

def toricBranchFixedMovingMeridianClass (i : Fin 4) (p : ToricBranchMeridianParameters i) :
    FundamentalGroup toricComplexBranchComplement toricBranchFixedMovingMeridianBasepoint :=
  let r := (fixedReference p.val.1).map g.continuous
  FundamentalGroup.fromPath (mk ((r.trans ((toricBranchMovingMeridian i p).map g.continuous)).trans r.symm))

private theorem fixedReference_zero : fixedReference 0 = Path.refl (s 0) := by
  apply DFunLike.ext
  intro t
  apply Subtype.ext
  change (toricBranchLowerStraightPath (section_below 0) (section_below 0) t).val = (s 0).val
  rw [toricBranchLowerStraightPath_coordinates, ← add_smul, sub_add_cancel, one_smul]

theorem toricBranchFixedMovingMeridianClass_eq_fromPath_of_zero (i : Fin 4)
    (p : ToricBranchMeridianParameters i) (hp : p.val.1 = 0) :
    toricBranchFixedMovingMeridianClass i p = FundamentalGroup.fromPath (mk
      (((toricBranchMovingMeridian i p).map g.continuous).cast
        (congrArg (fun x : ℝ => g (s x)) hp.symm) (congrArg (fun x : ℝ => g (s x)) hp.symm))) := by
  rcases p with ⟨⟨x, r⟩, hr⟩
  change x = 0 at hp
  subst x
  have h : (fixedReference 0).map g.continuous = Path.refl (g (s 0)) := by
    rw [fixedReference_zero]
    rfl
  unfold toricBranchFixedMovingMeridianClass
  simp only [h, Path.refl_symm, Path.cast_rfl_rfl]
  apply congrArg FundamentalGroup.fromPath
  apply Path.Homotopic.Quotient.eq.mpr
  let P := (toricBranchMovingMeridian i ⟨(0, r), hr⟩).map g.continuous
  exact ((Path.Homotopic.refl_trans P).hcomp (Path.Homotopic.refl (Path.refl (g (s 0))))).trans
    (Path.Homotopic.trans_refl P)

private theorem fixedReference_homotopic_trans {x y : ℝ} (B : Path (s x) (s y))
    (hB : ∀ t, (B t).val.2.im < 0) :
    ((fixedReference x).trans B).Homotopic (fixedReference y) := by
  refine toricBranchLowerReferencePaths_homotopic _ _ ?_ (fixedReference_below y)
  intro t
  rw [Path.trans_apply]
  split_ifs
  · exact fixedReference_below x _
  · exact hB _

/-- A moving loop relation with a lower reference path gives equality
of the corresponding meridian classes at the fixed basepoint. -/
theorem toricBranchFixedMovingMeridianClass_eq_of_transport (i : Fin 4)
    (p q : ToricBranchMeridianParameters i) (B : Path (s p.val.1) (s q.val.1))
    (hB : ∀ t, (B t).val.2.im < 0)
    (h : (((B.map g.continuous).trans ((toricBranchMovingMeridian i q).map g.continuous)).trans
      (B.map g.continuous).symm).Homotopic ((toricBranchMovingMeridian i p).map g.continuous)) :
    toricBranchFixedMovingMeridianClass i p = toricBranchFixedMovingMeridianClass i q := by
  have hRef := (fixedReference_homotopic_trans B hB).map g
  have hHom := referencePath_absorb_basepoint_transport ((fixedReference p.val.1).map g.continuous)
    (B.map g.continuous) ((fixedReference q.val.1).map g.continuous)
    ((toricBranchMovingMeridian i p).map g.continuous) ((toricBranchMovingMeridian i q).map g.continuous)
    (by simpa only [Path.map_trans] using hRef) h
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr hHom)

/-- The common-basepoint meridian class is constant within a real
chamber that misses all crossings involving its label. -/
theorem toricBranchFixedMovingMeridianClass_eq_of_no_collision (i : Fin 4)
    (p q : ToricBranchMeridianParameters i) (hOrder : p.val.1 ≤ q.val.1)
    (hNo : ∀ k, k ≠ i → (toricBranchArrangementCollision i k : ℝ) ∉ Set.Icc p.val.1 q.val.1) :
    toricBranchFixedMovingMeridianClass i p = toricBranchFixedMovingMeridianClass i q := by
  let γ := toricBranchMeridianParameterPath_of_no_collision i p q hOrder hNo
  let B := toricBranchMovingMeridianBasePath i γ
  have hB (t : I) : (B t).val.2.im < 0 := section_below (γ t).val.1
  have h := toricBranchFixedMovingMeridianClass_eq_of_transport i (γ 0) (γ 1) B hB
    (by simpa only [Path.map_trans, Path.map_symm] using
      (toricBranchMovingMeridian_along_parameter_path i γ).map g)
  simpa only [γ.source, γ.target] using h

/-- A local commutation relation transported along paths below the
punctures holds at the common fixed basepoint. -/
theorem toricBranchFixedMovingMeridianClass_commute_of_transport (i k : Fin 4)
    (p : ToricBranchMeridianParameters i) (q : ToricBranchMeridianParameters k)
    (B : Path (s p.val.1) (s q.val.1)) (hB : ∀ t, (B t).val.2.im < 0)
    (h : Commute (FundamentalGroup.fromPath (mk ((toricBranchMovingMeridian i p).map g.continuous)))
      (FundamentalGroup.fromPath (mk (((B.map g.continuous).trans
        ((toricBranchMovingMeridian k q).map g.continuous)).trans (B.map g.continuous).symm)))) :
    Commute (toricBranchFixedMovingMeridianClass i p) (toricBranchFixedMovingMeridianClass k q) := by
  let A := (fixedReference p.val.1).map g.continuous
  let C := (fixedReference q.val.1).map g.continuous
  let P := (toricBranchMovingMeridian i p).map g.continuous
  let Q := (toricBranchMovingMeridian k q).map g.continuous
  let B' := B.map g.continuous
  let Q' := (B'.trans Q).trans B'.symm
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath A.symm
  have he := h.map e.toMonoidHom
  change Commute (e (FundamentalGroup.fromPath (mk P))) (e (FundamentalGroup.fromPath (mk Q'))) at he
  have hP : e (FundamentalGroup.fromPath (mk P)) = toricBranchFixedMovingMeridianClass i p :=
    fundamentalGroup_conjugate_fromPath A P
  have hQ : e (FundamentalGroup.fromPath (mk Q')) = toricBranchFixedMovingMeridianClass k q := by
    rw [show e (FundamentalGroup.fromPath (mk Q')) =
        FundamentalGroup.fromPath (mk ((A.trans Q').trans A.symm)) from fundamentalGroup_conjugate_fromPath A Q']
    have hRef := (fixedReference_homotopic_trans B hB).map g
    have hPath := referencePath_absorb_basepoint_transport A B' C Q' Q
      (by simpa only [A, B', C, Path.map_trans] using hRef) (Path.Homotopic.refl Q')
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr hPath)
  rw [hP, hQ] at he
  exact he

end

end Uniruledness.AbelianCover
