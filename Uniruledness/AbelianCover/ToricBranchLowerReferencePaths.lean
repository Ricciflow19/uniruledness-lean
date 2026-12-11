import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Uniruledness.AbelianCover.ToricBranchMovingMeridians

/-!
# Homotopies of reference paths below the four punctures
-/

namespace Uniruledness.AbelianCover

open Set unitInterval

noncomputable section

private abbrev X := ToricBranchArrangementRealComplement

private def lowerRealSlice : Set (ℝ × ℂ) := {v | v.2.im < 0}

private theorem lowerRealSlice_convex : Convex ℝ lowerRealSlice :=
  (convex_Iio (0 : ℝ)).linear_preimage (Complex.imCLM.toLinearMap.comp (LinearMap.snd ℝ ℝ ℂ))

private def lowerReferenceInclusion : C(lowerRealSlice, X) :=
  ⟨fun p => ⟨p.val, fun i he => by
    have h : p.val.2.im < 0 := p.property
    rw [he, Complex.ofReal_im] at h
    exact (lt_irrefl (0 : ℝ)) h⟩, continuous_subtype_val.subtype_mk _⟩

private def lowerReferenceLift {a b : lowerRealSlice}
    (p : Path (lowerReferenceInclusion a) (lowerReferenceInclusion b))
    (hp : ∀ t, (p t).val.2.im < 0) : Path a b where
  toFun t := ⟨(p t).val, hp t⟩
  continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
  source' := Subtype.ext (congrArg Subtype.val p.source)
  target' := Subtype.ext (congrArg Subtype.val p.target)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
/-- Reference paths in the lower half-plane of the moving real slice
are homotopic whenever their endpoints agree. -/
theorem toricBranchLowerReferencePaths_homotopic {a b : X} (p q : Path a b)
    (hp : ∀ t, (p t).val.2.im < 0) (hq : ∀ t, (q t).val.2.im < 0) :
    p.Homotopic q := by
  let a' : lowerRealSlice := ⟨a.val, p.source ▸ hp 0⟩
  let b' : lowerRealSlice := ⟨b.val, p.target ▸ hp 1⟩
  let P := lowerReferenceLift (a := a') (b := b') p hp
  let Q := lowerReferenceLift (a := a') (b := b') q hq
  letI : ContractibleSpace lowerRealSlice := lowerRealSlice_convex.contractibleSpace ⟨a.val, a'.property⟩
  have h := (SimplyConnectedSpace.paths_homotopic P Q).map lowerReferenceInclusion
  have hP : P.map lowerReferenceInclusion.continuous = p := DFunLike.ext _ _ (fun _ => rfl)
  have hQ : Q.map lowerReferenceInclusion.continuous = q := DFunLike.ext _ _ (fun _ => rfl)
  rwa [hP, hQ] at h

end

end Uniruledness.AbelianCover
