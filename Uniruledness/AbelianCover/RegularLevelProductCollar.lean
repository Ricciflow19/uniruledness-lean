import Uniruledness.AbelianCover.RegularLevelLocalMaps
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph

/-! A product collar gives the prescribed diffeomorphism of a regular
level with its collar cross-section. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {I M P F H : Type*} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace P] [ChartedSpace H P]
  {J : ModelWithCorners ℝ F H} {d : ℕ} {f : M → ℝ} {a : ℝ}

private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)

set_option maxHeartbeats 3600000 in
/-- Where the height is a product collar's second coordinate, it has
nonzero differential. -/
theorem regularLevel_mfderiv_ne_zero_of_productCollar
    (hf : ContMDiff (Model I) 𝓘(ℝ, ℝ) ∞ f)
    (U : Opens M) (T : Opens ℝ) (D : (P × T) ≃ₘ^∞⟮J.prod 𝓘(ℝ, ℝ), Model I⟯ U)
    (hHeight : ∀ p : P × T, f (D p).1 = p.2.1) (x : U) :
    mfderiv (Model I) 𝓘(ℝ, ℝ) f x.1 ≠ 0 := by
  let p := D.symm x
  let γ (s : T) := (D (p.1, s)).1
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (Model I) ∞ γ :=
    contMDiff_subtype_val.comp
      (D.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  have hEq : f ∘ γ = (Subtype.val : T → ℝ) := funext fun s => hHeight (p.1, s)
  have hγx : γ p.2 = x.1 := congrArg Subtype.val (D.apply_symm_apply x)
  intro hZero
  have hChain := mfderiv_comp p.2 ((hf (γ p.2)).mdifferentiableAt (by simp))
    ((hγ p.2).mdifferentiableAt (by simp))
  have hZero' : mfderiv (Model I) 𝓘(ℝ, ℝ) f (γ p.2) = 0 := by
    rw [hγx, hZero]
  rw [hEq] at hChain
  let C : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : T → ℝ) p.2
  let G : ℝ →L[ℝ] (I → ℝ) := mfderiv 𝓘(ℝ, ℝ) (Model I) γ p.2
  let F : (I → ℝ) →L[ℝ] ℝ := mfderiv (Model I) 𝓘(ℝ, ℝ) f (γ p.2)
  have hComp : C = F.comp G := hChain
  have hF : F = 0 := hZero'
  let A := (isLocalDiffeomorph_opensInclusion (I := 𝓘(ℝ, ℝ)) T p.2).mfderivToContinuousLinearEquiv (by simp)
  let v : TangentSpace 𝓘(ℝ, ℝ) p.2 := (1 : ℝ)
  have hA : A v = A 0 := by
    rw [A.map_zero]
    change C 1 = 0
    rw [hComp, hF, ContinuousLinearMap.zero_comp]
    rfl
  exact one_ne_zero (show (1 : ℝ) = 0 from A.injective hA)

set_option maxHeartbeats 3600000 in
/-- The slice of a product collar at height a is diffeomorphic to its
regular level, using the given sliced atlas on that level. -/
def RegularLevelAtlas.productCollarDiffeomorph (A : RegularLevelAtlas (I := I) f a d)
    (U : Opens M) (T : Opens ℝ) (ha : a ∈ T)
    (D : (P × T) ≃ₘ^∞⟮J.prod 𝓘(ℝ, ℝ), Model I⟯ U)
    (hHeight : ∀ p : P × T, f (D p).1 = p.2.1)
    (hCover : ∀ x, f x = a → x ∈ U) :
    letI := A.chartedSpace
    P ≃ₘ^∞⟮J, Model (Fin d)⟯ {x // f x = a} := by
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
  · apply (A.contMDiff_into_iff J g).mpr
    have hSlice : ContMDiff J (J.prod 𝓘(ℝ, ℝ)) ∞ (fun p : P => (p, s)) :=
      contMDiff_id.prodMk contMDiff_const
    exact (_root_.contMDiff_subtype_val (U := U)).comp (D.contMDiff.comp hSlice)
  · have hJ : ContMDiff (Model (Fin d)) (Model I) ∞ j :=
      (ContMDiff.subtypeVal_comp_iff U j).mp A.contMDiff_subtype_val
    exact contMDiff_fst.comp (D.symm.contMDiff.comp hJ)

end

end Uniruledness.AbelianCover
