import Uniruledness.AbelianCover.MixedChartRamification

/-!
# The differential bases on a transverse mixed chart and its base
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential

universe u

noncomputable section

variable (K A : Type u) [CommRing K] [CommRing A] [Algebra K A]

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The transverse coordinates and their active cubic roots give
bases for the ordinary differential modules on the two affine charts. -/
theorem mixedChartCotangent_coordinate_bases (a r : Fin 3 → A) (J : Finset (Fin 3))
    (hr : ∀ i ∈ J, r i = a i) (hUnit : ∀ i ∉ J, IsUnit (a i)) (h3 : IsUnit (3 : A))
    [Etale (cubeChartCoordinateMap K A r)] :
    ∃ b₀ : Module.Basis (Fin 3) A Ω[A⁄K], ∃ b₁ : Module.Basis (Fin 3) (CubicRootAlgebra a) Ω[CubicRootAlgebra a⁄K],
      (∀ i, b₀ i = D K A (r i)) ∧
      (∀ i, b₁ i = D K (CubicRootAlgebra a) (mixedChartAffineCoordinates A a r J i)) := by
  let P := CubicRootAlgebra a
  let w := mixedChartAffineCoordinates A a r J
  have he := mixedChartToAffineSpace_etale K A a r J hr hUnit h3
  rw [mixedChartToAffineSpace_eq_coordinateMap] at he
  letI : Etale (cubeChartCoordinateMap K P w) := he
  obtain ⟨b₀, hb₀⟩ := exists_etaleCoordinateDifferentialBasis K A r
  obtain ⟨b₁, hb₁⟩ := exists_etaleCoordinateDifferentialBasis K P w
  exact ⟨b₀, b₁, hb₀, hb₁⟩

end

end Uniruledness.AbelianCover
