import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# A section is an open immersion if it is so on an open cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Topology

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A section that is an open immersion on every source chart is an
open immersion globally. -/
theorem section_isOpenImmersion_of_charts {X Y : Scheme.{u}}
    (p : Y ⟶ X) (s : X ⟶ Y) (hs : s ≫ p = 𝟙 X) (C : X.OpenCover)
    (hC : ∀ i : C.I₀, IsOpenImmersion (C.f i ≫ s)) : IsOpenImmersion s := by
  have hBase (x : X) : p (s x) = x :=
    congrArg (fun f : X ⟶ X => f x) hs
  apply IsOpenImmersion.iff_isIso_stalkMap.mpr
  constructor
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap s.continuous ?_ ?_
    · exact fun x y h => (hBase x).symm.trans ((congrArg p h).trans (hBase y))
    · intro U hU
      have hImage : (s : X → Y) '' U =
          ⋃ i : C.I₀, (C.f i ≫ s) '' ((C.f i : C.X i → X) ⁻¹' U) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          let i := C.idx x
          obtain ⟨z, hz⟩ := C.covers x
          refine Set.mem_iUnion.mpr ⟨i, z, ?_, congrArg s hz⟩
          change C.f i z ∈ U
          rwa [show C.f i z = x from hz]
        · intro hy
          obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
          exact ⟨C.f i z, hz, rfl⟩
      rw [hImage]
      apply isOpen_iUnion
      intro i
      let _ : IsOpenImmersion (C.f i ≫ s) := hC i
      exact (C.f i ≫ s).isOpenEmbedding.isOpenMap _ (hU.preimage (C.f i).continuous)
  · intro x
    let i := C.idx x
    obtain ⟨z, hz⟩ := C.covers x
    let _ : IsOpenImmersion (C.f i ≫ s) := hC i
    have h : IsIso ((C.f i ≫ s).stalkMap z) := inferInstance
    rw [Scheme.Hom.stalkMap_comp] at h
    let _ : IsIso (s.stalkMap (C.f i z) ≫ (C.f i).stalkMap z) := h
    have hIso := IsIso.of_isIso_comp_right (s.stalkMap (C.f i z)) ((C.f i).stalkMap z)
    rwa [show C.f i z = x from hz] at hIso

end Uniruledness.AbelianCover
