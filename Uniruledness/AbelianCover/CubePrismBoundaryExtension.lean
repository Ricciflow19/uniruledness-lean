import Uniruledness.AbelianCover.CubeBoundaryHomotopyExtension

/-! Regard a cube prism as a cube with one extra coordinate.
Its boundary includes the two end faces and the side wall. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped unitInterval Topology

noncomputable section

variable (ι : Type*)

/-- The prism over a cube has one additional coordinate. -/
def cubePrismHomeomorph : (I × (I^ι)) ≃ₜ (I^(Option ι)) where
  toFun p := fun i => i.elim p.1 p.2
  invFun p := (p none, fun i => p (some i))
  left_inv _ := rfl
  right_inv p := funext (fun i => by cases i <;> rfl)
  continuous_toFun := continuous_pi fun i => by
    cases i with
    | none => exact continuous_fst
    | some j => exact (continuous_apply j).comp continuous_snd
  continuous_invFun := (continuous_apply none).prodMk
    (continuous_pi fun i => continuous_apply (some i))

/-- The end faces and side wall of a cube prism. -/
def cubePrismBoundary : Set (I × (I^ι)) :=
  {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ Cube.boundary ι}

/-- The extra coordinate makes precisely the end faces of the
prism into the additional faces of the cube. -/
theorem cubePrismHomeomorph_boundary_iff (p : I × (I^ι)) :
    cubePrismHomeomorph ι p ∈ Cube.boundary (Option ι) ↔ p ∈ cubePrismBoundary ι := by
  constructor
  · rintro ⟨_ | i, h⟩
    · exact h.elim Or.inl (fun h => Or.inr (Or.inl h))
    · exact Or.inr (Or.inr ⟨i, h⟩)
  · rintro (h | h | ⟨i, hi⟩)
    · exact ⟨none, Or.inl h⟩
    · exact ⟨none, Or.inr h⟩
    · exact ⟨some i, hi⟩

/-- Restrict the prism homeomorphism to the boundary. -/
def cubePrismBoundaryHomeomorph : cubePrismBoundary ι ≃ₜ Cube.boundary (Option ι) := by
  let e := cubePrismHomeomorph ι
  let f (x : cubePrismBoundary ι) : Cube.boundary (Option ι) :=
    ⟨e x.val, (cubePrismHomeomorph_boundary_iff ι x.val).mpr x.property⟩
  let g (y : Cube.boundary (Option ι)) : cubePrismBoundary ι :=
    ⟨e.symm y.val, (cubePrismHomeomorph_boundary_iff ι (e.symm y.val)).mp
      ((e.apply_symm_apply y.val).symm ▸ y.property)⟩
  exact
    { toFun := f
      invFun := g
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

/-- A homotopy specified on the entire boundary of a cube prism
extends over the prism. -/
theorem exists_cube_prism_boundary_homotopy_extension
    [Fintype ι] {X : Type*} [TopologicalSpace X] (f : C(I × (I^ι), X))
    (h : C(I × cubePrismBoundary ι, X)) (h₀ : ∀ z, h (0, z) = f z.val) :
    ∃ F : C(I × (I × (I^ι)), X), (∀ z, F (0, z) = f z) ∧
      ∀ t (z : cubePrismBoundary ι), F (t, z.val) = h (t, z) := by
  let e := cubePrismHomeomorph ι
  let b := cubePrismBoundaryHomeomorph ι
  let f' := f.comp ⟨e.symm, e.symm.continuous⟩
  let w : C(I × Cube.boundary (Option ι), I × cubePrismBoundary ι) :=
    ⟨fun p => (p.1, b.symm p.2), continuous_fst.prodMk (b.symm.continuous.comp continuous_snd)⟩
  let h' := h.comp w
  have hInit (z : Cube.boundary (Option ι)) : h' (0, z) = f' z.val := h₀ (b.symm z)
  obtain ⟨F, hF₀, hF⟩ := exists_cube_boundary_homotopy_extension (Option ι) f' h' hInit
  refine ⟨F.comp ⟨fun p => (p.1, e p.2), continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩, ?_, ?_⟩
  · intro z
    exact (hF₀ (e z)).trans (congrArg f (e.symm_apply_apply z))
  · intro t z
    exact (hF t (b z)).trans (congrArg (fun q : cubePrismBoundary ι => h (t, q)) (b.symm_apply_apply z))

end

end Uniruledness.AbelianCover
