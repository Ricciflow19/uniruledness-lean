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

end

end Uniruledness.AbelianCover
