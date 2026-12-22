import Uniruledness.AbelianCover.BoundaryCollarPushIntoInterior
import Uniruledness.AbelianCover.BoundaryCollarShrink
import Uniruledness.AbelianCover.ProperCylindricalEndAtPuncture

/-! A compact boundary collar can be pushed in after
puncturing, by shrinking the collar away from the puncture. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev CollarTime := Set.Ico (0 : ℝ) 1

variable {W : Type} [TopologicalSpace W] [T2Space W]

/-- Restricting to an open subset and deleting a point commute
as topological subspaces of the original space. -/
def openIntersectionPunctureHomeomorph (U : Opens W) (p : U) :
    ↥(Subtype.val ⁻¹' (U : Set W) : Set (puncturedManifoldOpen p.val)) ≃ₜ puncturedManifoldOpen p where
  toFun x := ⟨⟨x.val.val, x.property⟩, fun h => x.val.property (congrArg Subtype.val h)⟩
  invFun y := ⟨⟨y.val.val, fun h => y.property (Subtype.ext h)⟩, y.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

set_option maxHeartbeats 5500000 in
/-- The interior of a collared space with a point removed
includes by a homotopy equivalence. Its inverse is a collar
push, idempotent when composed with the inclusion. -/
theorem exists_punctured_collar_interior_homotopyEquiv
    {B : Type} [TopologicalSpace B] [CompactSpace B] {O : Opens W} (p : O)
    (U : Opens W) (e : (B × CollarTime) ≃ₜ U)
    (hBoundary : (O : Set W)ᶜ ⊆ U)
    (hZero : ∀ b, (e (b, ⟨0, le_rfl, zero_lt_one⟩)).val ∉ O)
    (hPositive : ∀ b t, 0 < t.val → (e (b, t)).val ∈ O) :
    ∃ E : ContinuousMap.HomotopyEquiv (puncturedManifoldOpen p.val) (puncturedManifoldOpen p),
      (∀ y, (E.invFun y).val = y.val.val) ∧
      ∀ x, E (E.invFun (E x)) = E x := by
  let Y := puncturedManifoldOpen p.val
  let T : Set Y := Subtype.val ⁻¹' (O : Set W)
  have hKeep (b : B) : (e (b, ⟨0, le_rfl, zero_lt_one⟩)).val ∈ Y := by
    intro he
    exact hZero b ((show (e (b, ⟨0, le_rfl, zero_lt_one⟩)).val = p.val from he).symm ▸ p.property)
  obtain ⟨V, F, hV, hF, _⟩ := exists_transferred_compact_boundary_collar U Y e hKeep
    (O : Set W) T hBoundary hPositive (id : Y → Y) IsOpenEmbedding.id
    (fun _ hx => hx) (fun x hx => ⟨x, hx, rfl⟩)
  obtain ⟨D, hInv, hIdem⟩ := exists_full_boundary_collar_interior_homotopyEquiv T V F hV hF
  let K := openIntersectionPunctureHomeomorph O p
  let E := D.trans K.toHomotopyEquiv
  refine ⟨E, ?_, ?_⟩
  · intro y
    change (D.invFun (K.symm y)).val = y.val.val
    rw [hInv]
    rfl
  · intro x
    change K (D (D.invFun (K.symm (K (D x))))) = K (D x)
    rw [K.symm_apply_apply, hIdem]

end

end Uniruledness.AbelianCover
