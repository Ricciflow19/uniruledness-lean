import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Open charts from mutually inverse maps on neighborhoods
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The chart can be taken entirely inside any prescribed eventual
conditions on the source and target. -/
theorem openChart_of_eventually_inverse_on {f : X → Y} {g : Y → X} {x : X} {y : Y}
    {P : X → Prop} {Q : Y → Prop}
    (hF : f x = y) (hG : g y = x)
    (hf : ∀ᶠ a in 𝓝 x, ContinuousAt f a ∧ g (f a) = a ∧ P a)
    (hg : ∀ᶠ b in 𝓝 y, ContinuousAt g b ∧ f (g b) = b ∧ Q b) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ y ∈ e.target ∧
      (e : X → Y) = f ∧ (e.symm : Y → X) = g ∧
      (∀ a ∈ e.source, P a) ∧ (∀ b ∈ e.target, Q b) := by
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
              map_source' := by
                intro a h
                refine ⟨h.2, ?_⟩
                change g (f a) ∈ U
                rw [(hU h.1).2.1]
                exact h.1
              map_target' := by
                intro b h
                refine ⟨h.2, ?_⟩
                change f (g b) ∈ V
                rw [(hV h.1).2.1]
                exact h.1
              left_inv' := fun _ h => (hU h.1).2.1
              right_inv' := fun _ h => (hV h.1).2.1 }
          continuousOn_toFun := hContF.mono inter_subset_left
          continuousOn_invFun := hContG.mono inter_subset_left }
      open_source := hContF.isOpen_inter_preimage hOpenU hOpenV
      open_target := hContG.isOpen_inter_preimage hOpenV hOpenU }
  have hx' : x ∈ e.source := ⟨hx, by change f x ∈ V; rwa [hF]⟩
  have hy' : y ∈ e.target := ⟨hy, by change g y ∈ U; rwa [hG]⟩
  exact ⟨e, hx', hy', rfl, rfl, fun _ h => (hU h.1).2.2, fun _ h => (hV h.1).2.2⟩

/-- Continuous maps inverse to one another near the chosen points
restrict to an open partial homeomorphism. -/
theorem openChart_of_eventually_inverse {f : X → Y} {g : Y → X} {x : X} {y : Y}
    (hF : f x = y) (hG : g y = x)
    (hf : ∀ᶠ a in 𝓝 x, ContinuousAt f a ∧ g (f a) = a)
    (hg : ∀ᶠ b in 𝓝 y, ContinuousAt g b ∧ f (g b) = b) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ y ∈ e.target ∧
      (e : X → Y) = f ∧ (e.symm : Y → X) = g := by
  obtain ⟨e, hx, hy, hE, hI, _, _⟩ := openChart_of_eventually_inverse_on hF hG
    (P := fun _ => True) (Q := fun _ => True)
    (hf.mono fun _ h => ⟨h.1, h.2, trivial⟩) (hg.mono fun _ h => ⟨h.1, h.2, trivial⟩)
  exact ⟨e, hx, hy, hE, hI⟩

end Uniruledness.AbelianCover
