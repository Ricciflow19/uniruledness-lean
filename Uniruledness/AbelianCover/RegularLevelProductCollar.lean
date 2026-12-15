import Uniruledness.AbelianCover.RegularLevelLocalMaps

/-! A product collar gives the prescribed diffeomorphism of a regular
level with its collar cross-section. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {I M P : Type*} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [TopologicalSpace P] {d : ℕ} [ChartedSpace (Fin d → ℝ) P] [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ P]
  {f : M → ℝ} {a : ℝ}

private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)

set_option maxHeartbeats 3600000 in
/-- The slice of a product collar at height a is diffeomorphic to its
regular level, using the given sliced atlas on that level. -/
def RegularLevelAtlas.productCollarDiffeomorph (A : RegularLevelAtlas (I := I) f a d)
    (U : Opens M) (T : Opens ℝ) (ha : a ∈ T)
    (D : (P × T) ≃ₘ^∞⟮(Model (Fin d)).prod 𝓘(ℝ, ℝ), Model I⟯ U)
    (hHeight : ∀ p : P × T, f (D p).1 = p.2.1)
    (hCover : ∀ x, f x = a → x ∈ U) :
    letI := A.chartedSpace
    P ≃ₘ^∞⟮Model (Fin d), Model (Fin d)⟯ {x // f x = a} := by
  let := A.chartedSpace
  let s : T := ⟨a, ha⟩
  let g (p : P) : {x // f x = a} := ⟨(D (p, s)).1, hHeight (p, s)⟩
  let j (x : {x // f x = a}) : U := ⟨x.1, hCover _ x.2⟩
  let k (x : {x // f x = a}) : P := (D.symm (j x)).1
  have hBack (x : {x // f x = a}) : (D.symm (j x)).2 = s := by
    apply Subtype.ext
    have h := hHeight (D.symm (j x))
    rw [D.apply_symm_apply] at h
    exact h.symm.trans x.2
  have hK (x : {x // f x = a}) : (k x, s) = D.symm (j x) := Prod.ext rfl (hBack x).symm
  refine
    { toFun := g
      invFun := k
      left_inv := fun p => by
        change (D.symm (j (g p))).1 = p
        have h : j (g p) = D (p, s) := rfl
        rw [h, D.symm_apply_apply]
      right_inv := fun x => by
        apply Subtype.ext
        change (D (k x, s)).1 = x.1
        rw [hK, D.apply_symm_apply]
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · apply (A.contMDiff_into_iff (Model (Fin d)) g).mpr
    have hSlice : ContMDiff (Model (Fin d)) ((Model (Fin d)).prod 𝓘(ℝ, ℝ)) ∞ (fun p : P => (p, s)) :=
      contMDiff_id.prodMk contMDiff_const
    exact (_root_.contMDiff_subtype_val (U := U)).comp (D.contMDiff.comp hSlice)
  · have hJ : ContMDiff (Model (Fin d)) (Model I) ∞ j :=
      (ContMDiff.subtypeVal_comp_iff U j).mp A.contMDiff_subtype_val
    exact contMDiff_fst.comp (D.symm.contMDiff.comp hJ)

end

end Uniruledness.AbelianCover
