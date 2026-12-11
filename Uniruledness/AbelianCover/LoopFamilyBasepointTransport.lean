import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Product

/-!
# Basepoint transport along a continuous family of loops
-/

namespace Uniruledness.AbelianCover

open unitInterval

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

end

end Uniruledness.AbelianCover
