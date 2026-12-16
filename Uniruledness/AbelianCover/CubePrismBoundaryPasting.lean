import Uniruledness.AbelianCover.CubePrismBoundaryExtension

/-! Paste a family of side-wall maps with fixed bottom and top
maps on the entire boundary of a cube prism. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped unitInterval Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- A finite-dimensional cubical boundary is closed. -/
theorem isClosed_cubeBoundary : IsClosed (Cube.boundary ι) := by
  have he : Cube.boundary ι = ⋃ i, {p : I^ι | p i = 0} ∪ {p : I^ι | p i = 1} := by
    ext p
    rw [mem_iUnion]
    rfl
  rw [he]
  exact isClosed_iUnion_of_finite (fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const))

/-- Paste the end faces and side wall of the prism, using the
given compatibility on their intersections. -/
theorem exists_cube_prism_boundary_pasting {X : Type*} [TopologicalSpace X]
    (f g : C(I^ι, X)) (h : C(I × (I × Cube.boundary ι), X))
    (h₀ : ∀ t (z : Cube.boundary ι), h (t, (0, z)) = f z.val)
    (h₁ : ∀ t (z : Cube.boundary ι), h (t, (1, z)) = g z.val) :
    ∃ H : C(I × cubePrismBoundary ι, X),
      (∀ t z, H (t, ⟨(0, z), Or.inl rfl⟩) = f z) ∧
      (∀ t z, H (t, ⟨(1, z), Or.inr (Or.inl rfl)⟩) = g z) ∧
      ∀ t u (z : Cube.boundary ι), H (t, ⟨(u, z.val), Or.inr (Or.inr z.property)⟩) = h (t, (u, z)) := by
  classical
  let Y := I × cubePrismBoundary ι
  let s (p : Y) := p.2.val.1
  let z (p : Y) := p.2.val.2
  let B := {p : Y | s p = 0}
  let T := {p : Y | s p = 1}
  let W := {p : Y | z p ∈ Cube.boundary ι}
  have hs : Continuous s := continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hz : Continuous z := continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have hB : IsClosed B := isClosed_eq hs continuous_const
  have hT : IsClosed T := isClosed_eq hs continuous_const
  have hW : IsClosed W := isClosed_cubeBoundary.preimage hz
  have hCover : B ∪ T ∪ W = univ := Set.eq_univ_of_forall fun x => by
    rcases x.2.property with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  let wall (p : W) : I × (I × Cube.boundary ι) :=
    (p.val.1, (s p.val, ⟨z p.val, p.property⟩))
  have hWall : Continuous wall :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((hs.comp continuous_subtype_val).prodMk ((hz.comp continuous_subtype_val).subtype_mk _))
  let H (p : Y) : X :=
    if hW : p ∈ W then h (wall ⟨p, hW⟩) else if p ∈ B then f (z p) else g (z p)
  have hBottom (p : Y) (hp : p ∈ B) : H p = f (z p) := by
    by_cases hw : p ∈ W
    · rw [show H p = h (wall ⟨p, hw⟩) from dite_eq_left hw]
      change h (p.1, (s p, ⟨z p, hw⟩)) = f (z p)
      change s p = 0 at hp
      rw [hp]
      exact h₀ p.1 ⟨z p, hw⟩
    · simp [H, hw, hp]
  have hTop (p : Y) (hp : p ∈ T) : H p = g (z p) := by
    by_cases hw : p ∈ W
    · rw [show H p = h (wall ⟨p, hw⟩) from dite_eq_left hw]
      change h (p.1, (s p, ⟨z p, hw⟩)) = g (z p)
      change s p = 1 at hp
      rw [hp]
      exact h₁ p.1 ⟨z p, hw⟩
    · have hnb : p ∉ B := fun h => zero_ne_one (h.symm.trans hp)
      simp [H, hw, hnb]
  have hBottom' : ContinuousOn H B := (f.continuous.comp hz).continuousOn.congr hBottom
  have hTop' : ContinuousOn H T := (g.continuous.comp hz).continuousOn.congr hTop
  have hWall' : ContinuousOn H W := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : W.domRestrict H = h ∘ wall := funext fun p => dite_eq_left p.property
    rw [he]
    exact h.continuous.comp hWall
  have hH : Continuous H := continuousOn_univ.mp
    (hCover ▸ (hBottom'.union_of_isClosed hTop' hB hT).union_of_isClosed hWall' (hB.union hT) hW)
  exact ⟨⟨H, hH⟩, fun t z => hBottom (t, ⟨(0, z), Or.inl rfl⟩) rfl,
    fun t z => hTop (t, ⟨(1, z), Or.inr (Or.inl rfl)⟩) rfl, fun _ _ z => dite_eq_left z.property⟩

end

end Uniruledness.AbelianCover
