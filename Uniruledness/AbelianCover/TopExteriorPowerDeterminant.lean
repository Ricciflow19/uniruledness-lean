import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Coefficients of the map on top exterior powers
-/

namespace Uniruledness.AbelianCover

open Module

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- On wedge products of bases, a map of free modules of the same
rank acts by its matrix determinant. -/
theorem topExteriorPower_map_basis {n : ℕ} (b : Basis (Fin n) R M)
    (c : Basis (Fin n) R N) (p : M →ₗ[R] N) :
    exteriorPower.map n p (exteriorPower.ιMulti R n b) =
      (LinearMap.toMatrix b c p).det • exteriorPower.ιMulti R n c := by
  classical
  let a := exteriorPower.ιMulti R n (M := N)
  let d := c.det.smulRight (a c)
  have hBasis : a c = d c := by
    change a c = c.det c • a c
    rw [c.det_self, one_smul]
  have h : a = d := by
    refine Basis.ext_alternating c fun i hi => ?_
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change a (c ∘ σ) = d (c ∘ σ)
    rw [a.map_perm, d.map_perm, hBasis]
  rw [exteriorPower.map_apply_ιMulti]
  calc
    a (p ∘ b) = d (p ∘ b) := congrArg (fun f => f (p ∘ b)) h
    _ = (LinearMap.toMatrix b c p).det • a c := by
      change c.det (p ∘ b) • a c = _
      have hMatrix : c.toMatrix (p ∘ b) = LinearMap.toMatrix b c p := by
        ext i j
        rw [Basis.toMatrix_apply, LinearMap.toMatrix_apply, Function.comp_apply]
      rw [Basis.det_apply, hMatrix]

end Uniruledness.AbelianCover
