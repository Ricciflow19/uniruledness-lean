import Uniruledness.AbelianCover.NormalizationRealBlowupTopology
import Uniruledness.AbelianCover.NormalizationMorsePresentationPSC
import Uniruledness.AbelianCover.SplitComplexCoordinateOrientation

/-!
# Standard Euclidean half-space coordinates for the cylinder and blow-up
-/

namespace Uniruledness.AbelianCover

open Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 3 → ℂ
private abbrev B := ℝ × (U × U)
private abbrev E7 := EuclideanSpace ℝ (Fin 7)
private abbrev H7 := EuclideanHalfSpace 7

/-- A real coordinate followed by a row of real coordinates, with
the distinguished half-space coordinate in the first position. -/
def realHalfSpaceConsLinearEquiv (m : ℕ) : (ℝ × (Fin m → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (show (ℝ × (Fin m → ℝ)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) from
    { toFun := fun p => WithLp.toLp 2 (Fin.cons p.1 p.2)
      invFun := fun w => (w 0, Fin.tail w.ofLp)
      left_inv := fun p => by
        apply Prod.ext
        · change Fin.cons (α := fun _ : Fin (m + 1) => ℝ) p.1 p.2 0 = p.1
          exact Fin.cons_zero _ _
        · funext i
          change Fin.cons (α := fun _ : Fin (m + 1) => ℝ) p.1 p.2 i.succ = p.2 i
          exact Fin.cons_succ _ _ _
      right_inv := fun w => by
        ext i
        exact congrFun (Fin.cons_self_tail w.ofLp) i
      map_add' := fun p q => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]
          rfl
        · simp only [Fin.cons_succ]
          rfl
      map_smul' := fun a p => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]
          rfl
        · simp only [Fin.cons_succ]
          rfl }).toContinuousLinearEquiv

@[simp] theorem realHalfSpaceConsLinearEquiv_first (m : ℕ) (p : ℝ × (Fin m → ℝ)) :
    realHalfSpaceConsLinearEquiv m p 0 = p.1 := rfl

@[simp] theorem realHalfSpaceConsLinearEquiv_symm_first (m : ℕ) (w : EuclideanSpace ℝ (Fin (m + 1))) :
    ((realHalfSpaceConsLinearEquiv m).symm w).1 = w 0 := rfl

/-- The product of the time coordinate and the native complex coordinate
model identified with standard seven-dimensional Euclidean coordinates. -/
def normalizationCylinderHalfSpaceLinearEquiv : (ℝ × V) ≃L[ℝ] E7 :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr normalizationMorseRealBasis.symm).trans
    (realHalfSpaceConsLinearEquiv 6)

@[simp] theorem normalizationCylinderHalfSpaceLinearEquiv_first (p : ℝ × V) :
    normalizationCylinderHalfSpaceLinearEquiv p 0 = p.1 := rfl

@[simp] theorem normalizationCylinderHalfSpaceLinearEquiv_symm_first (w : E7) :
    (normalizationCylinderHalfSpaceLinearEquiv.symm w).1 = w 0 := rfl

/-- The radial, fixed-base, and projective coordinates of the blow-up
identified linearly with standard seven-dimensional coordinates. -/
def normalizationBlowupHalfSpaceLinearEquiv : B ≃L[ℝ] E7 :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr splitComplexCoordinateLinearEquiv).trans
    normalizationCylinderHalfSpaceLinearEquiv

@[simp] theorem normalizationBlowupHalfSpaceLinearEquiv_first (p : B) :
    normalizationBlowupHalfSpaceLinearEquiv p 0 = p.1 := rfl

@[simp] theorem normalizationBlowupHalfSpaceLinearEquiv_symm_first (w : E7) :
    (normalizationBlowupHalfSpaceLinearEquiv.symm w).1 = w 0 := rfl

/-- The temporal half-space with complex ordinary coordinates is
homeomorphic to the standard Euclidean half-space. -/
def normalizationCylinderHalfSpaceHomeomorph : {p : ℝ × V // 0 ≤ p.1} ≃ₜ H7 where
  toFun p := ⟨normalizationCylinderHalfSpaceLinearEquiv p.val, p.property⟩
  invFun w := ⟨normalizationCylinderHalfSpaceLinearEquiv.symm w.val, w.property⟩
  left_inv p := Subtype.ext (normalizationCylinderHalfSpaceLinearEquiv.symm_apply_apply p.val)
  right_inv w := Subtype.ext (normalizationCylinderHalfSpaceLinearEquiv.apply_symm_apply w.val)
  continuous_toFun := (normalizationCylinderHalfSpaceLinearEquiv.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (normalizationCylinderHalfSpaceLinearEquiv.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- The radial-product half-space of the actual blow-up is homeomorphic
to the standard seven-dimensional Euclidean half-space. -/
def normalizationBlowupHalfSpaceHomeomorph : RealNormalBlowupHalfSpace ≃ₜ H7 where
  toFun p := ⟨normalizationBlowupHalfSpaceLinearEquiv p.val, p.property⟩
  invFun w := ⟨normalizationBlowupHalfSpaceLinearEquiv.symm w.val, w.property⟩
  left_inv p := Subtype.ext (normalizationBlowupHalfSpaceLinearEquiv.symm_apply_apply p.val)
  right_inv w := Subtype.ext (normalizationBlowupHalfSpaceLinearEquiv.apply_symm_apply w.val)
  continuous_toFun := (normalizationBlowupHalfSpaceLinearEquiv.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (normalizationBlowupHalfSpaceLinearEquiv.symm.continuous.comp continuous_subtype_val).subtype_mk _

end

end Uniruledness.AbelianCover
