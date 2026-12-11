import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Convex.Contractible
import Uniruledness.AbelianCover.ProductPathFiberTransport

/-!
# Basepoint transport along a continuous family of loops
-/

namespace Uniruledness.AbelianCover

open unitInterval Path.Homotopic.Quotient

noncomputable section

private def intervalPath : Path (0 : I) 1 where
  toFun := id
  continuous_toFun := continuous_id
  source' := rfl
  target' := rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A square of loops identifies the initial loop with the final loop
after conjugation by the path of their basepoints. -/
theorem loopFamily_basepoint_conjugation_homotopic {X : Type*} [TopologicalSpace X] {a b : X}
    (F : C(I × I, X)) (p : Path a a) (q : Path b b) (r : Path a b)
    (hp : ∀ t, F (0, t) = p t) (hq : ∀ t, F (1, t) = q t)
    (h₀ : ∀ t, F (t, 0) = r t) (h₁ : ∀ t, F (t, 1) = r t) :
    ((r.trans q).trans r.symm).Homotopic p := by
  letI : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace
    ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let bottom := intervalPath.prod (Path.refl (0 : I))
  let right := (Path.refl (1 : I)).prod intervalPath
  let top := intervalPath.symm.prod (Path.refl (1 : I))
  let left := (Path.refl (0 : I)).prod intervalPath
  let exterior := (bottom.trans right).trans top
  have hA : a = F (0, 0) := ((hp 0).trans p.source).symm
  have hB : a = F (0, 1) := ((hp 1).trans p.target).symm
  have h := ((SimplyConnectedSpace.paths_homotopic exterior left).map F).pathCast hA hB
  have hExterior : (exterior.map F.continuous).cast hA hB = (r.trans q).trans r.symm := by
    apply DFunLike.ext
    intro t
    change F (exterior t) = ((r.trans q).trans r.symm) t
    simp only [exterior, Path.trans_apply]
    split_ifs
    · exact h₀ _
    · exact hq _
    · exact h₁ (σ _)
  have hLeft : (left.map F.continuous).cast hA hB = p :=
    DFunLike.ext _ _ hp
  rwa [hExterior, hLeft] at h

/-- Surjectivity on fundamental groups transfers along any path of basepoints. -/
theorem fundamentalGroup_map_surjective_along_path {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {a b : X} (p : Path a b)
    (h : Function.Surjective (FundamentalGroup.map f a)) :
    Function.Surjective (FundamentalGroup.map f b) := by
  intro g
  let P := mk (p.map f.continuous)
  let Q := mk p
  obtain ⟨v, hv⟩ := h (FundamentalGroup.fromPath
    ((P.trans (FundamentalGroup.toPath g)).trans P.symm))
  refine ⟨FundamentalGroup.fromPath ((Q.symm.trans (FundamentalGroup.toPath v)).trans Q), ?_⟩
  have hv' := congrArg FundamentalGroup.toPath hv
  change (FundamentalGroup.toPath v).map f = (P.trans (FundamentalGroup.toPath g)).trans P.symm at hv'
  apply congrArg FundamentalGroup.fromPath
  change ((Q.symm.trans (FundamentalGroup.toPath v)).trans Q).map f = FundamentalGroup.toPath g
  simp only [productPath_map_trans, productPath_map_symm, hv', ← mk_map, Q]
  change ((P.symm.trans ((P.trans (FundamentalGroup.toPath g)).trans P.symm)).trans P) =
    FundamentalGroup.toPath g
  rw [← trans_assoc P.symm (P.trans (FundamentalGroup.toPath g)) P.symm,
    ← trans_assoc P.symm P (FundamentalGroup.toPath g), symm_trans, refl_trans,
    trans_assoc, symm_trans, trans_refl]

set_option backward.isDefEq.respectTransparency false in
theorem fundamentalGroup_conjugate_fromPath {X : Type*} [TopologicalSpace X] {a b : X}
    (r : Path a b) (p : Path b b) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath r.symm (FundamentalGroup.fromPath (mk p)) =
      FundamentalGroup.fromPath (mk ((r.trans p).trans r.symm)) := by
  first
  | change FundamentalGroup.fromPath (((mk r.symm).symm.trans (mk p)).trans (mk r.symm)) = _
  | change FundamentalGroup.fromPath ((mk r.symm).symm.trans ((mk p).trans (mk r.symm))) = _
  have hR : (mk r).symm.symm = mk r := by
    change mk r.symm.symm = mk r
    rw [Path.symm_symm]
  simp only [mk_trans, mk_symm, hR, trans_assoc]

private def conjugatedLoopClass {X : Type*} [TopologicalSpace X] {a b : X}
    (r : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b b) :
    Path.Homotopic.Quotient a a :=
  (r.trans q).trans r.symm

private theorem conjugatedLoopClass_trans {X : Type*} [TopologicalSpace X] {a b c : X}
    (r : Path.Homotopic.Quotient a b) (s : Path.Homotopic.Quotient b c)
    (q : Path.Homotopic.Quotient c c) :
    conjugatedLoopClass (r.trans s) q = conjugatedLoopClass r (conjugatedLoopClass s q) := by
  simp only [conjugatedLoopClass, pathQuotient_symm_of_trans, trans_assoc]

/-- A transport of the small meridian does not change the based class
when its reference path is carried along the same homotopy. -/
theorem referencePath_conjugated_loop_homotopic {X : Type*} [TopologicalSpace X]
    {a b c d : X} (u : Path a b) (v : Path a c) (r : Path b d) (s : Path c d)
    (p : Path c c) (q : Path d d) (hRef : (u.trans r).Homotopic (v.trans s))
    (hLoop : ((s.trans q).trans s.symm).Homotopic p) :
    ((u.trans ((r.trans q).trans r.symm)).trans u.symm).Homotopic ((v.trans p).trans v.symm) := by
  apply Path.Homotopic.Quotient.eq.mp
  simp only [mk_trans, mk_symm]
  change conjugatedLoopClass (mk u) (conjugatedLoopClass (mk r) (mk q)) =
    conjugatedLoopClass (mk v) (mk p)
  have hv : (mk u).trans (mk r) = (mk v).trans (mk s) := by
    simpa only [mk_trans] using Path.Homotopic.Quotient.eq.mpr hRef
  have hp : conjugatedLoopClass (mk s) (mk q) = mk p := by
    simpa only [conjugatedLoopClass, mk_trans, mk_symm] using Path.Homotopic.Quotient.eq.mpr hLoop
  rw [← conjugatedLoopClass_trans, hv, conjugatedLoopClass_trans, hp]

/-- The same transported loop is obtained when its basepoint path is
absorbed into the reference path from the fixed basepoint. -/
theorem referencePath_absorb_basepoint_transport {X : Type*} [TopologicalSpace X] {o a b : X}
    (r : Path o a) (s : Path a b) (t : Path o b) (p : Path a a) (q : Path b b)
    (hRef : (r.trans s).Homotopic t) (hLoop : ((s.trans q).trans s.symm).Homotopic p) :
    ((r.trans p).trans r.symm).Homotopic ((t.trans q).trans t.symm) := by
  apply Path.Homotopic.Quotient.eq.mp
  simp only [mk_trans, mk_symm]
  change conjugatedLoopClass (mk r) (mk p) = conjugatedLoopClass (mk t) (mk q)
  have hR : (mk r).trans (mk s) = mk t := by
    simpa only [mk_trans] using Path.Homotopic.Quotient.eq.mpr hRef
  have hQ : conjugatedLoopClass (mk s) (mk q) = mk p := by
    simpa only [conjugatedLoopClass, mk_trans, mk_symm] using Path.Homotopic.Quotient.eq.mpr hLoop
  rw [← hQ, ← conjugatedLoopClass_trans, hR]

end

end Uniruledness.AbelianCover
