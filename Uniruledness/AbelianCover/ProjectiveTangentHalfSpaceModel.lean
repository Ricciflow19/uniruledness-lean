import Uniruledness.AbelianCover.RealProjectiveThreeCharts
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The product of four-dimensional half-space with ordinary three-space
as the standard seven-dimensional half-space
-/

namespace Uniruledness.AbelianCover

open Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev E7 := EuclideanSpace ℝ (Fin 7)
private abbrev H4 := EuclideanHalfSpace 4
private abbrev H7 := EuclideanHalfSpace 7
private abbrev U := Fin 3 → ℝ

/-- Linear coordinate concatenation, keeping the boundary coordinate in
the first position. -/
def projectiveTangentHalfModelLinearEquiv : (E4 × U) ≃L[ℝ] E7 :=
  (show (E4 × U) ≃ₗ[ℝ] E7 from
    { toFun := fun p => WithLp.toLp 2 (Fin.append p.1.ofLp p.2)
      invFun := fun w => (WithLp.toLp 2 (fun i => w (Fin.castAdd 3 i)),
        fun j => w (Fin.natAdd 4 j))
      left_inv := fun p => by
        apply Prod.ext
        · ext i
          exact Fin.append_left _ _ i
        · funext j
          exact Fin.append_right _ _ j
      right_inv := fun w => by
        ext k
        refine Fin.addCases (m := 4) (n := 3) ?_ ?_ k
        · intro i
          exact Fin.append_left _ _ i
        · intro j
          exact Fin.append_right _ _ j
      map_add' := fun p q => by
        ext k
        refine Fin.addCases (m := 4) (n := 3) ?_ ?_ k
        · intro i
          change Fin.append (p + q).1.ofLp (p + q).2 (Fin.castAdd 3 i) =
            Fin.append p.1.ofLp p.2 (Fin.castAdd 3 i) + Fin.append q.1.ofLp q.2 (Fin.castAdd 3 i)
          rw [Fin.append_left, Fin.append_left, Fin.append_left]
          rfl
        · intro j
          change Fin.append (p + q).1.ofLp (p + q).2 (Fin.natAdd 4 j) =
            Fin.append p.1.ofLp p.2 (Fin.natAdd 4 j) + Fin.append q.1.ofLp q.2 (Fin.natAdd 4 j)
          rw [Fin.append_right, Fin.append_right, Fin.append_right]
          rfl
      map_smul' := fun a p => by
        ext k
        refine Fin.addCases (m := 4) (n := 3) ?_ ?_ k
        · intro i
          change Fin.append (a • p).1.ofLp (a • p).2 (Fin.castAdd 3 i) =
            a * Fin.append p.1.ofLp p.2 (Fin.castAdd 3 i)
          rw [Fin.append_left, Fin.append_left]
          rfl
        · intro j
          change Fin.append (a • p).1.ofLp (a • p).2 (Fin.natAdd 4 j) =
            a * Fin.append p.1.ofLp p.2 (Fin.natAdd 4 j)
          rw [Fin.append_right, Fin.append_right]
          rfl }).toContinuousLinearEquiv

@[simp] theorem projectiveTangentHalfModelLinearEquiv_first (p : E4 × U) :
    projectiveTangentHalfModelLinearEquiv p 0 = p.1 0 := rfl

@[simp] theorem projectiveTangentHalfModelLinearEquiv_symm_first (w : E7) :
    (projectiveTangentHalfModelLinearEquiv.symm w).1 0 = w 0 := rfl

/-- The ordinary product half-space chart identified with the standard
seven-dimensional half-space by the linear equivalence. -/
def projectiveTangentHalfModelHomeomorph : H4 × U ≃ₜ H7 where
  toFun p := ⟨projectiveTangentHalfModelLinearEquiv (p.1.val, p.2), p.1.property⟩
  invFun w :=
    (⟨(projectiveTangentHalfModelLinearEquiv.symm w.val).1, w.property⟩,
      (projectiveTangentHalfModelLinearEquiv.symm w.val).2)
  left_inv := by
    intro p
    have h := projectiveTangentHalfModelLinearEquiv.symm_apply_apply (p.1.val, p.2)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (Prod.snd : E4 × U → U) h)
  right_inv := fun w => Subtype.ext (projectiveTangentHalfModelLinearEquiv.apply_symm_apply w.val)
  continuous_toFun := (projectiveTangentHalfModelLinearEquiv.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  continuous_invFun := (((projectiveTangentHalfModelLinearEquiv.symm.continuous.comp continuous_subtype_val).fst).subtype_mk _).prodMk
    ((projectiveTangentHalfModelLinearEquiv.symm.continuous.comp continuous_subtype_val).snd)

theorem projectiveTangentHalfModelHomeomorph_model_apply (p : H4 × U) :
    (𝓡∂ 7) (projectiveTangentHalfModelHomeomorph p) =
      projectiveTangentHalfModelLinearEquiv ((𝓡∂ 4) p.1, p.2) := rfl

theorem projectiveTangentHalfModelHomeomorph_inverse_coordinates (w : E7) (hw : w ∈ range (𝓡∂ 7)) :
    let p := projectiveTangentHalfModelHomeomorph.symm ((𝓡∂ 7).symm w)
    ((𝓡∂ 4) p.1, p.2) = projectiveTangentHalfModelLinearEquiv.symm w := by
  change projectiveTangentHalfModelLinearEquiv.symm ((𝓡∂ 7) ((𝓡∂ 7).symm w)) = _
  rw [(𝓡∂ 7).right_inv hw]

end

end Uniruledness.AbelianCover
