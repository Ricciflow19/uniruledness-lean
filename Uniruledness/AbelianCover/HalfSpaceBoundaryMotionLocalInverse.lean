import Uniruledness.AbelianCover.HalfSpaceFiniteBoundaryMotion
import Uniruledness.AbelianCover.HalfSpaceProductModel

/-!
# A strictly inward motion gives a smooth half-space local inverse
-/

namespace Uniruledness.AbelianCover

open Function Filter Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev U (d : ℕ) := Fin d → ℝ
private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
private abbrev H (d : ℕ) := EuclideanHalfSpace (d+1)
private abbrev I (d : ℕ) := 𝓡∂ (d+1)

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (H d) M] [IsManifold (I d) ∞ M]
  {move : ℝ → M → M} {c : OpenPartialHomeomorph M (H d)}

/-- Split the half-space model into the time coordinate and the zero
normal-coordinate point on the boundary face. -/
def halfSpaceBoundaryMotionModel (d : ℕ) : E d →L[ℝ] ℝ × E d :=
  let L := realHalfSpaceConsLinearEquiv d
  let P : ℝ × U d →L[ℝ] ℝ × E d :=
    (ContinuousLinearMap.fst ℝ ℝ (U d)).prod
      ((L : ℝ × U d →L[ℝ] E d).comp
        ((0 : ℝ × U d →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (U d))))
  P.comp (L.symm : E d →L[ℝ] ℝ × U d)

@[simp] theorem halfSpaceBoundaryMotionModel_apply (d : ℕ) (t : ℝ) (z : U d) :
    halfSpaceBoundaryMotionModel d (realHalfSpaceConsLinearEquiv d (t,z)) =
      (t,realHalfSpaceConsLinearEquiv d (0,z)) := by
  simp [halfSpaceBoundaryMotionModel]

/-- The boundary motion formula read as an ordinary map on the ambient
half-space. -/
def HalfSpaceBoundaryMotionExtension.collarFormula {w : E d}
    (F : HalfSpaceBoundaryMotionExtension move c w) : E d → E d :=
  F.formula ∘ halfSpaceBoundaryMotionModel d

@[simp] theorem HalfSpaceBoundaryMotionExtension.collarFormula_apply {w : E d}
    (F : HalfSpaceBoundaryMotionExtension move c w) (t : ℝ) (z : U d) :
    F.collarFormula (realHalfSpaceConsLinearEquiv d (t,z)) =
      F.formula (t, realHalfSpaceConsLinearEquiv d (0,z)) := by
  simp [HalfSpaceBoundaryMotionExtension.collarFormula]

/-- The time-zero slice is fixed pointwise by the collar formula. -/
theorem HalfSpaceBoundaryMotionExtension.collarFormula_zero {w : E d}
    (F : HalfSpaceBoundaryMotionExtension move c w) (z : U d) :
    F.collarFormula (realHalfSpaceConsLinearEquiv d (0,z)) = realHalfSpaceConsLinearEquiv d (0,z) := by
  rw [F.collarFormula_apply,F.zero_identity]

set_option maxHeartbeats 6000000 in
/-- Positive normal velocity and the identity on the zero face make
the ordinary differential of the collar formula invertible. -/
theorem HalfSpaceBoundaryMotionExtension.collarFormula_localInverse (z : U d)
    (F : HalfSpaceBoundaryMotionExtension move c (realHalfSpaceConsLinearEquiv d (0,z)))
    (hPos : 0 < F.normalVelocity) (R : Set (E d))
    (hR : R ∈ 𝓝 (realHalfSpaceConsLinearEquiv d (0,z))) :
    ∃ e : PartialDiffeomorph (I d) (I d) (H d) (H d) ∞,
      (⟨realHalfSpaceConsLinearEquiv d (0,z),le_rfl⟩ : H d) ∈ e.source ∧
      ∀ x ∈ e.source, x.val ∈ R ∧ (e x).val = F.collarFormula x.val := by
  let L := realHalfSpaceConsLinearEquiv d
  let w := L (0,z)
  let Q := halfSpaceBoundaryMotionModel d
  have hQw : Q w = (0,w) := halfSpaceBoundaryMotionModel_apply d 0 z
  have hQT : Tendsto Q (𝓝 w) (𝓝 (0,w)) := by
    have h := Q.continuous.continuousAt (x := w)
    change Tendsto Q (𝓝 w) (𝓝 (Q w)) at h
    rwa [hQw] at h
  have hSm : ∀ᶠ v in 𝓝 w, ContDiffAt ℝ ∞ F.collarFormula v := by
    filter_upwards [hQT.eventually F.smoothNear] with v hv
    change ContDiffAt ℝ ∞ (F.formula ∘ Q) v
    exact hv.comp v Q.contDiff.contDiffAt
  let D₀ := fderiv ℝ F.formula (0,w)
  let D := D₀.comp Q
  have hDer₀ : HasFDerivAt F.formula D₀ (Q w) := by
    rw [hQw]
    exact (F.smoothNear.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hDer : HasFDerivAt F.collarFormula D w := hDer₀.comp w Q.hasFDerivAt
  have hD (t : ℝ) (y : U d) : D (L (t,y)) = t • D₀ (1,0) + L (0,y) := by
    change D₀ (Q (L (t,y))) = _
    rw [halfSpaceBoundaryMotionModel_apply]
    have hSplit : ((t,L (0,y)) : ℝ × E d) = t • ((1,0) : ℝ × E d) + (0,L (0,y)) := by
      apply Prod.ext <;> simp
    rw [hSplit,map_add,map_smul]
    exact congrArg (fun a => t • D₀ (1,0) + a) (F.fderiv_space (L (0,y)))
  have hInj : Injective D := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro x hx
    change x = 0
    have hZero : D x = 0 := hx
    obtain ⟨⟨t,y⟩,rfl⟩ := L.surjective x
    rw [hD] at hZero
    have hFirst := congrArg (fun q : E d => q 0) hZero
    change t * D₀ (1,0) 0 + 0 = 0 at hFirst
    have hn : 0 < D₀ (1,0) 0 := hPos
    have ht : t = 0 := by
      rw [add_zero] at hFirst
      exact (mul_eq_zero.mp hFirst).resolve_right hn.ne'
    subst t
    have hEq : L (0,y) = 0 := by simpa using hZero
    exact hEq
  let D' := (LinearEquiv.ofBijective D.toLinearMap ⟨hInj,LinearMap.injective_iff_surjective.mp hInj⟩).toContinuousLinearEquiv
  have hDer' : HasFDerivAt F.collarFormula (D' : E d →L[ℝ] E d) w := hDer
  have hBoundary : ∀ᶠ y in 𝓝 z, F.collarFormula (L (0,y)) 0 = 0 :=
    Filter.Eventually.of_forall (fun y => by rw [F.collarFormula_zero]; rfl)
  have hNormal : 0 < D' (L (1,0)) 0 := by
    change 0 < D (L (1,0)) 0
    rw [hD]
    simp only [one_smul,show L (0,0) = 0 from L.map_zero,add_zero]
    exact hPos
  exact exists_halfSpaceLocalDiffeomorph_of_smooth_extension F.collarFormula z D' R hR hSm hDer' hBoundary hNormal

end

end Uniruledness.AbelianCover
