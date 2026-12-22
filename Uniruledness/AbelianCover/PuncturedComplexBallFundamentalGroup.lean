import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Uniruledness.AbelianCover.PuncturedComplexDiskFundamentalGroup

/-!
# Fundamental groups of complex coordinate balls with deleted hyperplanes
-/

namespace Uniruledness.AbelianCover

open Set

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev complexBallAvoidingCoordinates (B : Finset ι) (z : ι → ℂ) (r : ℝ) :=
  ↥(Metric.ball z r ∩ {v : ι → ℂ | ∀ j ∈ B, v j ≠ 0})

private abbrev Inactive (B : Finset ι) := {j : ι // j ∉ B}

private theorem complexBallCoordinate_mem {B : Finset ι} {z : ι → ℂ} {r : ℝ} (hr : 0 < r)
    (v : complexBallAvoidingCoordinates B z r) (j : ι) : v.val j ∈ Metric.ball (z j) r := by
  have h := (congrArg (fun W : Set (ι → ℂ) => v.val ∈ W) (ball_pi z hr)).mp v.property.1
  exact (mem_univ_pi.mp h) j

private def assembleComplexCoordinates {B : Finset ι} {z : ι → ℂ} {r : ℝ}
    (v : (∀ j : B, puncturedComplexDisk r) × (∀ j : Inactive B, Metric.ball (z j.val) r))
    (j : ι) : ℂ :=
  if h : j ∈ B then (v.1 ⟨j, h⟩).val else (v.2 ⟨j, h⟩).val

private theorem assembleComplexCoordinates_mem {B : Finset ι} {z : ι → ℂ} {r : ℝ}
    (hr : 0 < r) (hz : ∀ j ∈ B, z j = 0)
    (v : (∀ j : B, puncturedComplexDisk r) × (∀ j : Inactive B, Metric.ball (z j.val) r)) :
    assembleComplexCoordinates v ∈ Metric.ball z r ∩ {w : ι → ℂ | ∀ j ∈ B, w j ≠ 0} := by
  constructor
  · rw [ball_pi z hr]
    apply mem_univ_pi.mpr
    intro j
    by_cases hj : j ∈ B
    · rw [assembleComplexCoordinates, dif_pos hj, hz j hj]
      exact (v.1 ⟨j, hj⟩).property.1
    · rw [assembleComplexCoordinates, dif_neg hj]
      exact (v.2 ⟨j, hj⟩).property
  · intro j hj hzero
    rw [assembleComplexCoordinates, dif_pos hj] at hzero
    exact (v.1 ⟨j, hj⟩).property.2 (mem_singleton_iff.mpr hzero)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
/-- A coordinate ball punctured along the indicated coordinate
hyperplanes is a product of punctured and ordinary disks. -/
def complexBallAvoidingCoordinates_homeomorph (B : Finset ι) (z : ι → ℂ) {r : ℝ}
    (hr : 0 < r) (hz : ∀ j ∈ B, z j = 0) :
    complexBallAvoidingCoordinates B z r ≃ₜ
      (∀ j : B, puncturedComplexDisk r) × (∀ j : Inactive B, Metric.ball (z j.val) r) where
  toFun v := ⟨fun j => ⟨v.val j.val, by
      have h := complexBallCoordinate_mem hr v j.val
      rw [hz j.val j.property] at h
      exact ⟨h, fun h0 => v.property.2 j.val j.property (mem_singleton_iff.mp h0)⟩⟩,
    fun j => ⟨v.val j.val, complexBallCoordinate_mem hr v j.val⟩⟩
  invFun v := ⟨assembleComplexCoordinates v, assembleComplexCoordinates_mem hr hz v⟩
  left_inv v := by
    apply Subtype.ext
    funext j
    change assembleComplexCoordinates _ j = v.val j
    unfold assembleComplexCoordinates
    split <;> rfl
  right_inv v := by
    apply Prod.ext
    · funext j
      apply Subtype.ext
      change assembleComplexCoordinates v j.val = (v.1 j).val
      simp [assembleComplexCoordinates, j.property]
    · funext j
      apply Subtype.ext
      change assembleComplexCoordinates v j.val = (v.2 j).val
      simp [assembleComplexCoordinates, j.property]
  continuous_toFun := by
    apply Continuous.prodMk <;> apply continuous_pi <;> intro j <;>
      exact ((continuous_apply j.val).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    by_cases hj : j ∈ B
    · simpa only [assembleComplexCoordinates, dif_pos hj, Function.comp_def] using
        continuous_subtype_val.comp ((continuous_apply (⟨j, hj⟩ : B)).comp continuous_fst)
    · simpa only [assembleComplexCoordinates, dif_neg hj, Function.comp_def] using
        continuous_subtype_val.comp ((continuous_apply (⟨j, hj⟩ : Inactive B)).comp continuous_snd)

set_option maxHeartbeats 12000000 in
/-- The local fundamental group has an integer winding coordinate for
each deleted hyperplane. -/
def complexBallAvoidingCoordinates_fundamentalGroupEquiv (B : Finset ι) (z : ι → ℂ) {r : ℝ}
    (hr : 0 < r) (hz : ∀ j ∈ B, z j = 0) (x : complexBallAvoidingCoordinates B z r) :
    FundamentalGroup (complexBallAvoidingCoordinates B z r) x ≃* (B → Multiplicative ℤ) := by
  let e := complexBallAvoidingCoordinates_homeomorph B z hr hz
  let p := e x
  let A := FundamentalGroup (∀ j : B, puncturedComplexDisk r) p.1
  let C := FundamentalGroup (∀ j : Inactive B, Metric.ball (z j.val) r) p.2
  letI (j : Inactive B) : ContractibleSpace (Metric.ball (z j.val) r) :=
    (convex_ball _ _).contractibleSpace ⟨z j.val, Metric.mem_ball_self hr⟩
  let eC := fundamentalGroupPiEquiv p.2
  letI : Subsingleton C := ⟨fun a b => eC.injective (Subsingleton.elim _ _)⟩
  let eA : A × C ≃* A := MulEquiv.ofBijective (MonoidHom.fst A C) ⟨
    fun _ _ h => Prod.ext h (Subsingleton.elim _ _), fun a => ⟨(a, 1), rfl⟩⟩
  let w (j : B) := puncturedComplexDiskFundamentalGroupEquiv (p.1 j)
  let eW : (∀ j : B, FundamentalGroup (puncturedComplexDisk r) (p.1 j)) ≃* (B → Multiplicative ℤ) :=
    { toFun := fun f j => w j (f j)
      invFun := fun f j => (w j).symm (f j)
      left_inv := fun f => funext fun j => (w j).symm_apply_apply (f j)
      right_inv := fun f => funext fun j => (w j).apply_symm_apply (f j)
      map_mul' := fun f g => funext fun j => map_mul (w j) (f j) (g j) }
  exact (fundamentalGroupHomeomorphEquiv e x).trans ((fundamentalGroupProdEquiv p.1 p.2).trans
    (eA.trans ((fundamentalGroupPiEquiv p.1).trans eW)))

end

end Uniruledness.AbelianCover
