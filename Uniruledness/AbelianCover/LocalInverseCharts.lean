import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Open charts from mutually inverse maps on neighborhoods
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Continuous maps inverse to one another near the chosen points
restrict to an open partial homeomorphism. -/
theorem openChart_of_eventually_inverse {f : X → Y} {g : Y → X} {x : X} {y : Y}
    (hF : f x = y) (hG : g y = x)
    (hf : ∀ᶠ a in 𝓝 x, ContinuousAt f a ∧ g (f a) = a)
    (hg : ∀ᶠ b in 𝓝 y, ContinuousAt g b ∧ f (g b) = b) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ y ∈ e.target ∧
      (e : X → Y) = f ∧ (e.symm : Y → X) = g := by
  obtain ⟨U, hU, hOpenU, hx⟩ := mem_nhds_iff.mp hf
  obtain ⟨V, hV, hOpenV, hy⟩ := mem_nhds_iff.mp hg
  have hContF : ContinuousOn f U := fun _ h => (hU h).1.continuousWithinAt
  have hContG : ContinuousOn g V := fun _ h => (hV h).1.continuousWithinAt
  let e : OpenPartialHomeomorph X Y :=
    { toPartialHomeomorph :=
        { toPartialEquiv :=
            { toFun := f
              invFun := g
              source := U ∩ f ⁻¹' V
              target := V ∩ g ⁻¹' U
              map_source' := fun _ h => ⟨h.2, (hU h.1).2.symm ▸ h.1⟩
              map_target' := fun _ h => ⟨h.2, (hV h.1).2.symm ▸ h.1⟩
              left_inv' := fun _ h => (hU h.1).2
              right_inv' := fun _ h => (hV h.1).2 }
          continuousOn_toFun := hContF.mono inter_subset_left
          continuousOn_invFun := hContG.mono inter_subset_left }
      open_source := hContF.isOpen_inter_preimage hOpenU hOpenV
      open_target := hContG.isOpen_inter_preimage hOpenV hOpenU }
  exact ⟨e, ⟨hx, hF.symm ▸ hy⟩, ⟨hy, hG.symm ▸ hx⟩, rfl, rfl⟩

end Uniruledness.AbelianCover
