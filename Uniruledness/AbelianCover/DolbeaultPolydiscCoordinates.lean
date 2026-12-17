import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Uniruledness.AbelianCover.DolbeaultAffineChange

/-!
# Isolating the first coordinate of a polydisk
-/

namespace Uniruledness.AbelianCover

open Metric Set

noncomputable section

/-- Separate the first complex coordinate from the remaining coordinates. -/
def complexPolydiscSplit (n : ℕ) :
    (Fin (n + 1) → ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ) :=
  (show (Fin (n + 1) → ℂ) ≃ₗ[ℂ] ((Fin n → ℂ) × ℂ) from
    { toFun := fun z => (Fin.tail z, z 0)
      invFun := fun p => Fin.cons p.2 p.1
      left_inv := Fin.cons_self_tail
      right_inv := fun p => by simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

@[simp]
theorem complexPolydiscSplit_apply (n : ℕ) (z : Fin (n + 1) → ℂ) :
    complexPolydiscSplit n z = (Fin.tail z, z 0) := rfl

@[simp]
theorem complexPolydiscSplit_symm_apply (n : ℕ) (z : (Fin n → ℂ) × ℂ) :
    (complexPolydiscSplit n).symm z = Fin.cons z.2 z.1 := rfl

/-- The sup-norm ball of the complex coordinate space is the product
of the disk of the first coordinate and the ball of the others. -/
theorem complexPolydiscSplit_mem_ball {n : ℕ} {r : ℝ} (hr : 0 < r) (z : Fin (n + 1) → ℂ) :
    z ∈ ball 0 r ↔ complexPolydiscSplit n z ∈ ball 0 r ×ˢ ball 0 r := by
  rw [complexPolydiscSplit_apply, Set.mem_prod]
  simp only [mem_ball_zero_iff, pi_norm_lt_iff hr]
  rw [Fin.forall_fin_succ]
  exact and_comm

variable (P : Type*) [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- Insert the separated disk back into a polydisk carrying parameters. -/
def complexPolydiscJoinWithParameter (n : ℕ) :
    ((P × (Fin n → ℂ)) × ℂ) ≃L[ℂ] (P × (Fin (n + 1) → ℂ)) :=
  (ContinuousLinearEquiv.prodAssoc ℂ P (Fin n → ℂ) ℂ).trans
    ((ContinuousLinearEquiv.refl ℂ P).prodCongr (complexPolydiscSplit n).symm)

@[simp]
theorem complexPolydiscJoinWithParameter_apply (n : ℕ) (p : P) (z : Fin n → ℂ) (w : ℂ) :
    complexPolydiscJoinWithParameter P n ((p, z), w) = (p, Fin.cons w z) := rfl

@[simp]
theorem complexPolydiscJoinWithParameter_symm_apply (n : ℕ) (p : P) (z : Fin (n + 1) → ℂ) :
    (complexPolydiscJoinWithParameter P n).symm (p, z) = ((p, Fin.tail z), z 0) := rfl

/-- Move a separated disk into the parameters after solving its equation. -/
def complexPolydiscSwapDisk (n : ℕ) :
    ((P × ℂ) × (Fin n → ℂ)) ≃L[ℂ] ((P × (Fin n → ℂ)) × ℂ) :=
  (ContinuousLinearEquiv.prodAssoc ℂ P ℂ (Fin n → ℂ)).trans
    (((ContinuousLinearEquiv.refl ℂ P).prodCongr
      (ContinuousLinearEquiv.prodComm ℂ ℂ (Fin n → ℂ))).trans
        (ContinuousLinearEquiv.prodAssoc ℂ P (Fin n → ℂ) ℂ).symm)

@[simp]
theorem complexPolydiscSwapDisk_apply (n : ℕ) (p : P) (z : Fin n → ℂ) (w : ℂ) :
    complexPolydiscSwapDisk P n ((p, w), z) = ((p, z), w) := rfl

@[simp]
theorem complexPolydiscSwapDisk_symm_apply (n : ℕ) (p : P) (z : Fin n → ℂ) (w : ℂ) :
    (complexPolydiscSwapDisk P n).symm ((p, z), w) = ((p, w), z) := rfl

end

end Uniruledness.AbelianCover
