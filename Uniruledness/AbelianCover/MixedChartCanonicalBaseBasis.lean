import Uniruledness.AbelianCover.MixedChartCanonicalCubeUnits

/-!
# The cubed canonical correction in a prescribed base cotangent frame
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential Module
open scoped BigOperators

universe u

noncomputable section

private theorem determinant_associated_of_source_bases
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {n : ℕ}
    (b b' : Basis (Fin n) R M) (c : Basis (Fin n) R N) (p : M →ₗ[R] N) :
    Associated (LinearMap.toMatrix b c p).det (LinearMap.toMatrix b' c p).det := by
  let f := c.det.compLinearMap p
  have hEval := congrArg (fun q : M [⋀^Fin n]→ₗ[R] R => q (fun i => b' i))
    (f.eq_smul_basis_det b)
  change c.det (p ∘ b') = c.det (p ∘ b) * b.det b' at hEval
  have hDet (d : Basis (Fin n) R M) : c.det (p ∘ d) = (LinearMap.toMatrix d c p).det := by
    rw [Basis.det_apply]
    apply congrArg Matrix.det
    ext i j
    rw [Basis.toMatrix_apply, LinearMap.toMatrix_apply, Function.comp_apply]
  rw [hDet b', hDet b] at hEval
  exact ⟨(b.isUnit_det b').unit, (congrArg (fun r : R => (LinearMap.toMatrix b c p).det * r)
    (b.isUnit_det b').unit_spec).trans hEval.symm⟩

variable (K A : Type u) [Field K] [CommRing A] [Algebra K A]

set_option maxHeartbeats 3700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The cubed determinant correction holds in a chosen base cotangent
frame, including the standard toric frame on an affine chart. -/
theorem mixedChartCotangent_cubed_determinant_in_base_basis
    (s : Fin 4 → A) (π : Equiv.Perm (Fin 4)) (v : Aˣ) (hv : s (π 3) = (v : A))
    (r : Fin 3 → A) (J : Finset (Fin 3))
    [IsDomain (CubicRootAlgebra (branchLocalRatio (s ∘ π) v))]
    (hr : ∀ j ∈ J, r j = branchLocalRatio (s ∘ π) v j)
    (hUnit : ∀ j ∉ J, IsUnit (branchLocalRatio (s ∘ π) v j)) (h3 : IsUnit (3 : A))
    [Etale (cubeChartCoordinateMap K A r)] (b : Basis (Fin 3) A Ω[A⁄K]) :
    let P := CubicRootAlgebra (branchLocalRatio (s ∘ π) v)
    ∃ c : Basis (Fin 3) P Ω[P⁄K],
      Associated ((LinearMap.toMatrix (b.baseChange P) c
        (KaehlerDifferential.mapBaseChange K A P)).det ^ 3)
        ((∏ j : Fin 4, algebraMap A P (s j)) ^ 2) := by
  let P := CubicRootAlgebra (branchLocalRatio (s ∘ π) v)
  obtain ⟨b₀, c, h⟩ :=
    mixedChartCotangent_fourBranches_cubed_determinant_associated K A s π v hv r J hr hUnit h3
  let p := KaehlerDifferential.mapBaseChange K A P
  obtain ⟨u, hu⟩ := determinant_associated_of_source_bases (b.baseChange P) (b₀.baseChange P) c p
  have hCube : Associated ((LinearMap.toMatrix (b.baseChange P) c p).det ^ 3)
      ((LinearMap.toMatrix (b₀.baseChange P) c p).det ^ 3) := by
    refine ⟨u ^ 3, ?_⟩
    rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]
  exact ⟨c, hCube.trans h⟩

end

end Uniruledness.AbelianCover
