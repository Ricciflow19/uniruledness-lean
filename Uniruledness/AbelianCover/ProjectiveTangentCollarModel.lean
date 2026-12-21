import Uniruledness.AbelianCover.ProjectiveTangentHalfSpaceModel
import Uniruledness.AbelianCover.HalfSpaceProductModel

/-!
# Product coordinates of a projectivized tangent collar
-/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev U := Fin 3 → ℝ
private abbrev E := EuclideanSpace ℝ (Fin 7)
private abbrev H := EuclideanHalfSpace 7
private abbrev I := 𝓡∂ 7
private abbrev J := 𝓘(ℝ,U × U)
private abbrev T := EuclideanHalfSpace 1
private abbrev E₁ := EuclideanSpace ℝ (Fin 1)
private abbrev I₁ := 𝓡∂ 1

/-- The collar coordinate order is time, fixed-base coordinates, then
affine projective fiber coordinates. -/
def projectiveTangentCollarLinearEquiv : (ℝ × (U × U)) ≃L[ℝ] E :=
  ((ContinuousLinearEquiv.prodAssoc ℝ ℝ U U).symm.trans
    ((realHalfSpaceConsLinearEquiv 3).prodCongr (ContinuousLinearEquiv.refl ℝ U))).trans
      projectiveTangentHalfModelLinearEquiv

@[simp] theorem projectiveTangentCollarLinearEquiv_apply (p : ℝ × (U × U)) :
    projectiveTangentCollarLinearEquiv p =
      projectiveTangentHalfModelLinearEquiv (realHalfSpaceConsLinearEquiv 3 (p.1,p.2.1),p.2.2) := rfl

@[simp] theorem projectiveTangentCollarLinearEquiv_first (p : ℝ × (U × U)) :
    projectiveTangentCollarLinearEquiv p 0 = p.1 := rfl

@[simp] theorem projectiveTangentCollarLinearEquiv_symm_first (w : E) :
    (projectiveTangentCollarLinearEquiv.symm w).1 = w 0 := by
  rw [← projectiveTangentCollarLinearEquiv_first (projectiveTangentCollarLinearEquiv.symm w),
    projectiveTangentCollarLinearEquiv.apply_symm_apply]

/-- The local projective collar has the product smooth structure on
the six ordinary coordinates and the inward half-line. -/
def projectiveTangentCollarModelDiffeomorph :
    ((U × U) × T) ≃ₘ^∞⟮J.prod I₁,I⟯ H := by
  let L := projectiveTangentCollarLinearEquiv
  let f (p : (U × U) × T) : H := ⟨L (p.2.val 0,p.1),p.2.property⟩
  let g (x : H) : (U × U) × T :=
    ((L.symm x.val).2,⟨halfSpaceTimeVector (x.val 0),by rw [halfSpaceTimeVector_first]; exact x.property⟩)
  have h₁ : LeftInverse g f := by
    intro p
    apply Prod.ext
    · change (L.symm (L (p.2.val 0,p.1))).2 = p.1
      rw [L.symm_apply_apply]
    · apply Subtype.ext
      exact halfSpaceTimeVector_of_coordinate _
  have h₂ : RightInverse g f := by
    intro x
    apply Subtype.ext
    change L (halfSpaceTimeVector (x.val 0) 0,(L.symm x.val).2) = x.val
    rw [halfSpaceTimeVector_first,← projectiveTangentCollarLinearEquiv_symm_first x.val]
    exact L.apply_symm_apply x.val
  let a : E₁ →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  let b : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 7 => ℝ) 0
  have ht : ContMDiff I₁ 𝓘(ℝ,ℝ) ∞ (fun t : T => t.val 0) :=
    a.contDiff.contMDiff.comp I₁.contMDiff
  have hf₀ : ContMDiff (J.prod I₁) 𝓘(ℝ,E) ∞ (fun p : (U × U) × T => L (p.2.val 0,p.1)) :=
    L.contDiff.contMDiff.comp ((ht.comp contMDiff_snd).prodMk_space contMDiff_fst)
  have hf : ContMDiff (J.prod I₁) I ∞ f := by
    have h := (I.contMDiffOn_symm (n := ∞)).comp hf₀.contMDiffOn
      (show MapsTo (fun p : (U × U) × T => L (p.2.val 0,p.1)) univ (range I) from
        fun p _ => mem_range_self (f p))
    exact contMDiffOn_univ.mp (h.congr (fun p _ => (I.left_inv (f p)).symm))
  have hg₀ : ContMDiff I J ∞ (fun x : H => (L.symm x.val).2) :=
    (contDiff_snd.comp L.symm.contDiff).contMDiff.comp I.contMDiff
  have hg₁ : ContMDiff I 𝓘(ℝ,E₁) ∞ (fun x : H => halfSpaceTimeVector (x.val 0)) :=
    (halfSpaceTimeVector.contDiff.comp b.contDiff).contMDiff.comp I.contMDiff
  have hg₂ : ContMDiff I I₁ ∞ (fun x : H => (g x).2) := by
    have h := (I₁.contMDiffOn_symm (n := ∞)).comp hg₁.contMDiffOn
      (show MapsTo (fun x : H => halfSpaceTimeVector (x.val 0)) univ (range I₁) from
        fun x _ => mem_range_self (g x).2)
    exact contMDiffOn_univ.mp (h.congr (fun x _ => (I₁.left_inv (g x).2).symm))
  exact ⟨⟨f,g,h₁,h₂⟩,hf,hg₀.prodMk hg₂⟩

@[simp] theorem projectiveTangentCollarModelDiffeomorph_apply (p : (U × U) × T) :
    (projectiveTangentCollarModelDiffeomorph p).val =
      projectiveTangentCollarLinearEquiv (p.2.val 0,p.1) := rfl

end

end Uniruledness.AbelianCover
