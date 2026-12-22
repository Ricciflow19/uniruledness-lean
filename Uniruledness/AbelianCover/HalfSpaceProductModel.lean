import Uniruledness.AbelianCover.NormalizationCylinderHalfSpaceModels
import Uniruledness.AbelianCover.SmoothOpenSubsetTransition

/-!
# The standard boundary-coordinate product model
-/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev U (d : ℕ) := Fin d → ℝ
private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
private abbrev H (d : ℕ) := EuclideanHalfSpace (d+1)
private abbrev I (d : ℕ) := 𝓡∂ (d+1)
private abbrev J (d : ℕ) := 𝓘(ℝ,U d)
private abbrev T := EuclideanHalfSpace 1
private abbrev E₁ := EuclideanSpace ℝ (Fin 1)
private abbrev I₁ := 𝓡∂ 1

/-- The ordinary Euclidean vector in the one-dimensional time model. -/
def halfSpaceTimeVector : ℝ →L[ℝ] E₁ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)

@[simp] theorem halfSpaceTimeVector_first (t : ℝ) : halfSpaceTimeVector t 0 = t := by
  simp [halfSpaceTimeVector]

theorem halfSpaceTimeVector_of_coordinate (v : E₁) : halfSpaceTimeVector (v 0) = v := by
  ext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  exact halfSpaceTimeVector_first _

/-- The product of boundary coordinates and the positive time coordinate
has the same smooth structure as standard Euclidean half-space. -/
def halfSpaceProductModelDiffeomorph (d : ℕ) :
    (U d × T) ≃ₘ^∞⟮(J d).prod I₁, I d⟯ H d := by
  let L := realHalfSpaceConsLinearEquiv d
  let f (p : U d × T) : H d := ⟨L (p.2.val 0,p.1),p.2.property⟩
  let g (x : H d) : U d × T :=
    ((L.symm x.val).2,⟨halfSpaceTimeVector (x.val 0), by rw [halfSpaceTimeVector_first]; exact x.property⟩)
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
    rw [halfSpaceTimeVector_first, ← realHalfSpaceConsLinearEquiv_symm_first d x.val]
    exact L.apply_symm_apply x.val
  let a : E₁ →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  let b : E d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (d+1) => ℝ) 0
  have ht : ContMDiff I₁ 𝓘(ℝ,ℝ) ∞ (fun t : T => t.val 0) :=
    a.contDiff.contMDiff.comp I₁.contMDiff
  have hf₀ : ContMDiff ((J d).prod I₁) 𝓘(ℝ,E d) ∞ (fun p : U d × T => L (p.2.val 0,p.1)) :=
    L.contDiff.contMDiff.comp ((ht.comp contMDiff_snd).prodMk_space contMDiff_fst)
  have hf : ContMDiff ((J d).prod I₁) (I d) ∞ f := by
    have h := ((I d).contMDiffOn_symm (n := ∞)).comp hf₀.contMDiffOn
      (show MapsTo (fun p : U d × T => L (p.2.val 0,p.1)) univ (range (I d)) from
        fun p _ => mem_range_self (f p))
    exact contMDiffOn_univ.mp (h.congr (fun p _ => ((I d).left_inv (f p)).symm))
  have hg₀ : ContMDiff (I d) (J d) ∞ (fun x : H d => (L.symm x.val).2) :=
    (contDiff_snd.comp L.symm.contDiff).contMDiff.comp (I d).contMDiff
  have hg₁ : ContMDiff (I d) 𝓘(ℝ,E₁) ∞ (fun x : H d => halfSpaceTimeVector (x.val 0)) :=
    (halfSpaceTimeVector.contDiff.comp b.contDiff).contMDiff.comp (I d).contMDiff
  have hg₂ : ContMDiff (I d) I₁ ∞ (fun x : H d => (g x).2) := by
    have h := (I₁.contMDiffOn_symm (n := ∞)).comp hg₁.contMDiffOn
      (show MapsTo (fun x : H d => halfSpaceTimeVector (x.val 0)) univ (range I₁) from
        fun x _ => mem_range_self (g x).2)
    exact contMDiffOn_univ.mp (h.congr (fun x _ => (I₁.left_inv (g x).2).symm))
  exact ⟨⟨f,g,h₁,h₂⟩,hf,hg₀.prodMk hg₂⟩

@[simp] theorem halfSpaceProductModelDiffeomorph_apply (d : ℕ) (p : U d × T) :
    (halfSpaceProductModelDiffeomorph d p).val = realHalfSpaceConsLinearEquiv d (p.2.val 0,p.1) := rfl

@[simp] theorem halfSpaceProductModelDiffeomorph_symm_apply_first (d : ℕ) (x : H d) :
    ((halfSpaceProductModelDiffeomorph d).symm x).1 = ((realHalfSpaceConsLinearEquiv d).symm x.val).2 := rfl

@[simp] theorem halfSpaceProductModelDiffeomorph_symm_apply_time (d : ℕ) (x : H d) :
    ((halfSpaceProductModelDiffeomorph d).symm x).2.val 0 = x.val 0 :=
  halfSpaceTimeVector_first _

end

end Uniruledness.AbelianCover
