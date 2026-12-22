import Uniruledness.AbelianCover.CubicRootDeckDifferentials

/-!
# Deck action in the differential coordinates of a mixed chart
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential
open scoped BigOperators

noncomputable section

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
variable (a r : Fin 3 → A) (J : Finset (Fin 3)) (t : Fin 3 → K) (ht : ∀ i, t i ^ 3 = 1)

private abbrev mixedDifferentialWeight (i : Fin 3) : CubicRootAlgebra a :=
  if i ∈ J then algebraMap K (CubicRootAlgebra a) (t i) else 1

set_option maxHeartbeats 2300000 in
set_option backward.isDefEq.respectTransparency false in
/-- In mixed coordinate differentials, a deck transform applies the root
scaling to each coefficient and then multiplies it by the character of
the differential in that direction. -/
theorem mixedChartCotangentDeck_coordinates
    (b : Module.Basis (Fin 3) (CubicRootAlgebra a) Ω[CubicRootAlgebra a⁄K])
    (hb : ∀ i, b i = D K (CubicRootAlgebra a) (mixedChartAffineCoordinates A a r J i))
    (x : Ω[CubicRootAlgebra a⁄K]) (i : Fin 3) :
    b.repr (cotangentOfAlgHom (mixedChartRootScale a t ht) x) i =
      mixedChartRootScale a t ht (b.repr x i) * mixedDifferentialWeight a J t i := by
  let σ := mixedChartRootScale a t ht
  let F := cotangentOfAlgHom σ
  have hBasis (j : Fin 3) : F (b j) = mixedDifferentialWeight a J t j • b j := by
    rw [hb j, mixedChartRootScale_differential]
    let xj := D K (CubicRootAlgebra a) (mixedChartAffineCoordinates A a r J j)
    by_cases h : j ∈ J
    · simp only [mixedDifferentialWeight, if_pos h]
      exact (IsScalarTower.algebraMap_smul (CubicRootAlgebra a) (t j) xj).symm
    · simp only [mixedDifferentialWeight, if_neg h]
      exact (one_smul (CubicRootAlgebra a) xj).symm
  have hExpand : (∑ j : Fin 3, b.repr x j • b j) = x := b.sum_repr x
  let l : Ω[CubicRootAlgebra a⁄K] →ₗ[CubicRootAlgebra a] CubicRootAlgebra a :=
    (Finsupp.lapply i).comp b.repr.toLinearMap
  calc
    b.repr (F x) i = l (F (∑ j : Fin 3, b.repr x j • b j)) := by rw [hExpand]; rfl
    _ = ∑ j : Fin 3, (σ (b.repr x j) * mixedDifferentialWeight a J t j) * Finsupp.single j 1 i := by
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      change b.repr (F (b.repr x j • b j)) i = _
      rw [show F (b.repr x j • b j) = σ (b.repr x j) • F (b j) from
        cotangentOfAlgHom_smul σ (b.repr x j) (b j), hBasis, map_smul, map_smul,
        Module.Basis.repr_self]
      simp only [Finsupp.smul_apply, smul_eq_mul, mul_assoc]
    _ = _ := by
      rw [Finset.sum_eq_single i]
      · simp [σ]
      · intro j _ hji
        simp [Finsupp.single_apply, hji, Ne.symm hji]
      · simp

/-- The eigenvector condition on a regular differential is equivalent to
the corresponding coefficient equations in all three mixed directions. -/
theorem mixedChartCotangentDeck_eigen_iff
    (b : Module.Basis (Fin 3) (CubicRootAlgebra a) Ω[CubicRootAlgebra a⁄K])
    (hb : ∀ i, b i = D K (CubicRootAlgebra a) (mixedChartAffineCoordinates A a r J i))
    (x : Ω[CubicRootAlgebra a⁄K]) (c : CubicRootAlgebra a) :
    cotangentOfAlgHom (mixedChartRootScale a t ht) x = c • x ↔
      ∀ i, mixedChartRootScale a t ht (b.repr x i) * mixedDifferentialWeight a J t i = c * b.repr x i := by
  constructor
  · intro h i
    rw [← mixedChartCotangentDeck_coordinates a r J t ht b hb x i, h, map_smul, Finsupp.smul_apply, smul_eq_mul]
  · intro h
    apply b.repr.injective
    apply Finsupp.ext
    intro i
    rw [mixedChartCotangentDeck_coordinates a r J t ht b hb x i, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact h i

end

end Uniruledness.AbelianCover
