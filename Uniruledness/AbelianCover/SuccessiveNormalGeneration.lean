import Mathlib.GroupTheory.PresentedGroup

/-! Normal generators of successive inclusion quotients
can be lifted to normal generators in the original group. -/

namespace Uniruledness.AbelianCover

open Function Set Subgroup

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- For successive fundamental group quotients, lift the
later normal generators through the earlier surjection.
The combined normal closure is exactly the kernel of
the composite. -/
theorem ker_comp_eq_normalClosure_union_of_surjective
    (f : G →* H) (g : H →* K) (hf : Surjective f)
    (A B : Set G) (hA : f.ker = normalClosure A)
    (hB : g.ker = normalClosure (f '' B)) :
    (g.comp f).ker = normalClosure (A ∪ B) := by
  let N := normalClosure (A ∪ B)
  have hAK : f.ker ≤ N := hA.symm ▸ normalClosure_mono subset_union_left
  have hBN : (normalClosure B : Subgroup G) ≤ N := normalClosure_mono subset_union_right
  have hN : g.ker ≤ N.map f := by
    rw [hB, ← map_normalClosure B f hf]
    exact Subgroup.map_mono hBN
  change (g.comp f).ker = N
  apply le_antisymm
  · intro x hx
    have he : f x ∈ g.ker := hx
    obtain ⟨y, hy, hxy⟩ := hN he
    have hd : x * y⁻¹ ∈ f.ker := by
      change f (x * y⁻¹) = 1
      rw [map_mul, map_inv, hxy, mul_inv_cancel]
    have hq := mul_mem (hAK hd) hy
    rwa [inv_mul_cancel_right] at hq
  · apply normalClosure_le_normal
    intro x hx
    change g (f x) = 1
    rcases hx with h | h
    · have hxA : x ∈ f.ker := hA.symm ▸ subset_normalClosure h
      rw [show f x = 1 from hxA, map_one]
    · exact (show f x ∈ g.ker from hB.symm ▸ subset_normalClosure ⟨x, h, rfl⟩)

/-- When the composite kills every element, the earlier
relations and lifted later relations normally generate
the original group. -/
theorem normalClosure_union_eq_top_of_trivial_composite
    (f : G →* H) (g : H →* K) (hf : Surjective f)
    (A B : Set G) (hA : f.ker = normalClosure A)
    (hB : g.ker = normalClosure (f '' B)) (htrivial : ∀ x, g (f x) = 1) :
    normalClosure (A ∪ B) = ⊤ := by
  rw [← ker_comp_eq_normalClosure_union_of_surjective f g hf A B hA hB]
  apply eq_top_iff.mpr
  intro x _
  exact htrivial x

end Uniruledness.AbelianCover
