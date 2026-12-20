import Uniruledness.AbelianCover.FreeSphereBasepointRebasing

/-! A surjection on based second homotopy lifts arbitrary free
sphere homotopy classes after changing the basepoint along a path. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped OnePoint

noncomputable section

variable {U X : Type*} [TopologicalSpace U] [TopologicalSpace X]

set_option maxHeartbeats 5500000 in
/-- Lift a sphere through a continuous map surjective on second
homotopy, up to free homotopy in its target. -/
theorem exists_sphere_lift_homotopic_of_secondHomotopy_surjective
    (f : C(U, X)) (u₀ : U)
    (hSurj : Surjective (homotopyGroupInducedMap (N := Fin 2) (x := u₀) f rfl))
    (s : C(OnePoint ℂ, X)) (γ : Path (f u₀) (s ∞)) :
    ∃ g : C(OnePoint ℂ, U), g ∞ = u₀ ∧ s.Homotopic (f.comp g) := by
  obtain ⟨s', hs', hHom⟩ := exists_homotopic_sphere_with_prescribed_basepoint s γ
  let P := onePointComplexGenLoop s' hs'
  obtain ⟨u, hu⟩ := hSurj (Quotient.mk'' P)
  obtain ⟨q, hq⟩ := Quotient.exists_rep u
  have he : (Quotient.mk'' (postcomposeGenLoop f rfl q) : HomotopyGroup (Fin 2) X (f u₀)) =
      Quotient.mk'' P := by
    rw [← hu, ← hq]
    rfl
  obtain ⟨H⟩ := Quotient.exact he.symm
  have hBoundary (t z w) (hz : z ∈ Cube.boundary (Fin 2)) (hw : w ∈ Cube.boundary (Fin 2)) :
      H (t, z) = H (t, w) := by
    rw [H.eq_fst t hz, H.eq_fst t hw]
    exact (GenLoop.boundary P z hz).trans (GenLoop.boundary P w hw).symm
  have hLift := onePointComplexSphereOfGenLoop_homotopic_of_boundarySweep P
    (postcomposeGenLoop f rfl q) H.toHomotopy hBoundary
  have hP : onePointComplexSphereOfGenLoop P = s' := by
    ext z
    obtain ⟨w, rfl⟩ := unitSquareOnePointComplex_surjective z
    rw [onePointComplexSphereOfGenLoop_apply_square]
    rfl
  have hQ : onePointComplexSphereOfGenLoop (postcomposeGenLoop f rfl q) =
      f.comp (onePointComplexSphereOfGenLoop q) := by
    ext z
    obtain ⟨w, rfl⟩ := unitSquareOnePointComplex_surjective z
    rw [onePointComplexSphereOfGenLoop_apply_square]
    change f (q ![w.1, w.2]) = f (onePointComplexSphereOfGenLoop q (unitSquareOnePointComplex w))
    rw [onePointComplexSphereOfGenLoop_apply_square]
  rw [hP, hQ] at hLift
  exact ⟨onePointComplexSphereOfGenLoop q, onePointComplexSphereOfGenLoop_apply_infty q, hHom.trans hLift⟩

end

end Uniruledness.AbelianCover
