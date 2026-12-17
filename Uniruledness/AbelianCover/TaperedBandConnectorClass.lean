import Uniruledness.AbelianCover.BandPathGeometry
import Mathlib.Topology.Subpath

/-! The longitudinal class of a tapered band is the concatenation
of its two fixed collar paths with the chosen connector. -/

namespace Uniruledness.AbelianCover

open Function Set Topology Path.Homotopic.Quotient
open scoped unitInterval

noncomputable section

private def bandT₁ : I := ⟨1 / 3, by norm_num [mem_Icc]⟩
private def bandT₂ : I := ⟨2 / 3, by norm_num [mem_Icc]⟩

variable {M : Type*} [TopologicalSpace M]

set_option maxHeartbeats 4700000 in
/-- The two pieces outside the middle third of a band's longitudinal
path are determined by its collars. Relative approximation retains
the class of their concatenation with the prescribed connector. -/
theorem bandLongitudinalPath_class_of_tapered_connector
    (left right f : C(BandPlane, M)) {x y : M} (p : Path x y)
    (hL : ∀ z, (bandCoordinates z).1 ≤ 1 / 3 → f z = left (bandInitialTaper z))
    (hR : ∀ z, 2 / 3 ≤ (bandCoordinates z).1 → f z = right (bandTerminalTaper z))
    (hM : ∀ z, (bandCoordinates z).1 ∈ Icc (1 / 3) (2 / 3) →
      f z = p (projIcc 0 1 zero_le_one (3 * (bandCoordinates z).1 - 1)))
    {g : C(bandRectangle 0 1, M)}
    (H : (f.comp (ContinuousMap.subtypeVal (bandRectangle 0 1))).HomotopyRel
      g (Subtype.val ⁻¹' (bandRectangle 0 (1 / 8) ∪ bandRectangle (7 / 8) 1)))
    (s : I) :
    ∃ (l : Path (g (bandPoint 0 s)) x) (r : Path y (g (bandPoint 1 s))),
      (∀ t : I, l t = left (bandInitialTaper (bandPoint (Icc.convexComb 0 bandT₁ t) s).val)) ∧
      (∀ t : I, r t = right (bandTerminalTaper (bandPoint (Icc.convexComb bandT₂ 1 t) s).val)) ∧
      mk (bandLongitudinalPath g s) = (mk l).trans ((mk p).trans (mk r)) := by
  let F := f.comp (ContinuousMap.subtypeVal (bandRectangle 0 1))
  let q := bandLongitudinalPath F s
  let v := bandLongitudinalPath g s
  have hCoord (t : I) : (bandCoordinates (bandPoint t s).val).1 = t.val := by
    change (bandCoordinates (bandCoordinates.symm (t.val, 2 * s.val - 1))).1 = t.val
    rw [bandCoordinates.apply_symm_apply]
  have hMiddle (u : I) : (q.subpath bandT₁ bandT₂) u = p u := by
    let t := Icc.convexComb bandT₁ bandT₂ u
    have ht : t.val = (1 - u.val) * (1 / 3) + u.val * (2 / 3) := Icc.coe_convexComb _ _ _
    have hBounds : t.val ∈ Icc (1 / 3 : ℝ) (2 / 3) :=
      ⟨by rw [ht]; linarith [u.property.1], by rw [ht]; linarith [u.property.2]⟩
    change f (bandPoint t s).val = p u
    have hClock : 3 * (bandCoordinates (bandPoint t s).val).1 - 1 = u.val := by
      rw [hCoord, ht]
      ring
    rw [hM _ ((hCoord t).symm ▸ hBounds), hClock, projIcc_val zero_le_one u]
  have hx : q bandT₁ = x := ((q.subpath bandT₁ bandT₂).source.symm.trans (hMiddle 0)).trans p.source
  have hy : q bandT₂ = y := ((q.subpath bandT₁ bandT₂).target.symm.trans (hMiddle 1)).trans p.target
  have hStart : (bandPoint 0 s).val ∈ bandRectangle 0 (1 / 8) := by
    change bandCoordinates (bandCoordinates.symm ((0 : I).val, 2 * s.val - 1)) ∈ Icc 0 (1 / 8) ×ˢ Icc (-1) 1
    rw [bandCoordinates.apply_symm_apply]
    refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
    constructor <;> linarith [s.property.1, s.property.2]
  have hEnd : (bandPoint 1 s).val ∈ bandRectangle (7 / 8) 1 := by
    change bandCoordinates (bandCoordinates.symm ((1 : I).val, 2 * s.val - 1)) ∈ Icc (7 / 8) 1 ×ˢ Icc (-1) 1
    rw [bandCoordinates.apply_symm_apply]
    refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
    constructor <;> linarith [s.property.1, s.property.2]
  have hS : q 0 = g (bandPoint 0 s) := H.fst_eq_snd (Or.inl hStart)
  have hT : q 1 = g (bandPoint 1 s) := H.fst_eq_snd (Or.inr hEnd)
  let l := (q.subpath 0 bandT₁).cast hS.symm hx.symm
  let r := (q.subpath bandT₂ 1).cast hy.symm hT.symm
  have hMidEq : (q.subpath bandT₁ bandT₂).cast hx.symm hy.symm = p :=
    DFunLike.ext _ _ hMiddle
  refine ⟨l, r, ?_, ?_, ?_⟩
  · intro t
    let u := Icc.convexComb (0 : I) bandT₁ t
    change f (bandPoint u s).val = _
    apply hL
    rw [hCoord, show u.val = (1 - t.val) * 0 + t.val * (1 / 3) from Icc.coe_convexComb _ _ _]
    linarith [t.property.2]
  · intro t
    let u := Icc.convexComb bandT₂ (1 : I) t
    change f (bandPoint u s).val = _
    apply hR
    rw [hCoord, show u.val = (1 - t.val) * (2 / 3) + t.val * 1 from Icc.coe_convexComb _ _ _]
    linarith [t.property.1]
  · have hTrack : mk q = mk (v.cast hS hT) := Path.Homotopic.Quotient.eq.mpr
      (bandLongitudinalPath_homotopic_of_relative_collars H s)
    have hConc := Path.Homotopic.mk_subpath_trans_mk_subpath q 0 bandT₂ 1
    rw [← Path.Homotopic.mk_subpath_trans_mk_subpath q 0 bandT₁ bandT₂, ← mk_trans, ← mk_trans,
      Path.subpath_zero_one, mk_cast, hTrack, mk_cast] at hConc
    have hQ := congrArg (fun w : Path.Homotopic.Quotient (q 0) (q 1) => w.cast hS.symm hT.symm) hConc
    have hBack : ((mk v).cast hS hT).cast hS.symm hT.symm = mk v := by
      rw [Path.Homotopic.Quotient.cast_cast]
      exact Path.Homotopic.Quotient.cast_rfl_rfl _
    change (mk (((q.subpath 0 bandT₁).trans (q.subpath bandT₁ bandT₂)).trans (q.subpath bandT₂ 1))).cast
      hS.symm hT.symm = ((mk v).cast hS hT).cast hS.symm hT.symm at hQ
    rw [hBack, ← mk_cast, Path.cast_trans _ _ _ hy.symm, Path.cast_trans _ _ _ hx.symm, hMidEq,
      mk_trans, mk_trans, trans_assoc] at hQ
    exact hQ.symm

end

end Uniruledness.AbelianCover
