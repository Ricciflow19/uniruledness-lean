import Uniruledness.AbelianCover.MixedChartCanonicalCubeUnits
import Uniruledness.AbelianCover.TopExteriorPowerDeterminant

/-!
# The cubed map of canonical generators on a mixed branch chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential
open scoped BigOperators TensorProduct

universe u

noncomputable section

private def tensorCube {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (x : M) :
    M ⊗[R] (M ⊗[R] M) :=
  x ⊗ₜ[R] (x ⊗ₜ[R] x)

private theorem tensorCube_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (r : R) (x : M) : tensorCube (R := R) (r • x) = r ^ 3 • tensorCube (R := R) x := by
  simp only [tensorCube, TensorProduct.smul_tmul_smul, pow_succ, pow_zero, one_mul, mul_assoc]

variable (K A : Type u) [Field K] [CommRing A] [Algebra K A]

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The map between cubed top exterior cotangent generators multiplies by
the squared product of the four branch equations times a regular unit. -/
theorem mixedChartCanonicalCube_wedge (s : Fin 4 → A) (π : Equiv.Perm (Fin 4))
    (v : Aˣ) (hv : s (π 3) = (v : A)) (r : Fin 3 → A) (J : Finset (Fin 3))
    [IsDomain (CubicRootAlgebra (branchLocalRatio (s ∘ π) v))]
    (hr : ∀ i ∈ J, r i = branchLocalRatio (s ∘ π) v i)
    (hUnit : ∀ i ∉ J, IsUnit (branchLocalRatio (s ∘ π) v i)) (h3 : IsUnit (3 : A))
    [Etale (cubeChartCoordinateMap K A r)] :
    let P := CubicRootAlgebra (branchLocalRatio (s ∘ π) v)
    ∃ b₀ : Module.Basis (Fin 3) A Ω[A⁄K], ∃ b₁ : Module.Basis (Fin 3) P Ω[P⁄K], ∃ u : Pˣ,
      tensorCube (R := P) (exteriorPower.map 3 (KaehlerDifferential.mapBaseChange K A P)
        (exteriorPower.ιMulti P 3 (b₀.baseChange P))) =
        (((∏ j : Fin 4, algebraMap A P (s j)) ^ 2) * (u : P)) •
          tensorCube (R := P) (exteriorPower.ιMulti P 3 b₁) := by
  let P := CubicRootAlgebra (branchLocalRatio (s ∘ π) v)
  obtain ⟨b₀, b₁, u, hu⟩ :=
    mixedChartCotangent_fourBranches_cubed_determinant_associated K A s π v hv r J hr hUnit h3
  refine ⟨b₀, b₁, u⁻¹, ?_⟩
  let D := (LinearMap.toMatrix (b₀.baseChange P) b₁
    (KaehlerDifferential.mapBaseChange K A P)).det
  have hD : D ^ 3 = ((∏ j : Fin 4, algebraMap A P (s j)) ^ 2) * (↑u⁻¹ : P) := by
    calc
      D ^ 3 = (D ^ 3 * (u : P)) * (↑u⁻¹ : P) := by
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = _ := congrArg (fun z : P => z * (↑u⁻¹ : P)) hu
  rw [topExteriorPower_map_basis, tensorCube_smul]
  change D ^ 3 • _ = _
  rw [hD]

end

end Uniruledness.AbelianCover
