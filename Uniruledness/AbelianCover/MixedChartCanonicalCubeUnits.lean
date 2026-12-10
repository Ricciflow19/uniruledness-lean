import Uniruledness.AbelianCover.MixedChartRamification

/-!
# The cubed ramification determinant up to a regular unit
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential
open scoped BigOperators

universe u

noncomputable section

variable (K A : Type u) [Field K] [CommRing A] [Algebra K A]

private theorem span_singleton_finset_prod {R ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → R) :
    (Ideal.span ({∏ i ∈ s, f i} : Set R)) = ∏ i ∈ s, Ideal.span ({f i} : Set R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.span_singleton_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ← Ideal.span_singleton_mul_span_singleton, ih]

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In a mixed chart whose cover ring is a domain, the cube of the
Y-to-X cotangent determinant differs from the squared full branch
product by a regular unit. -/
theorem mixedChartCotangent_cubed_determinant_associated (a r : Fin 3 → A) (J : Finset (Fin 3))
    [IsDomain (CubicRootAlgebra a)]
    (hr : ∀ i ∈ J, r i = a i) (hUnit : ∀ i ∉ J, IsUnit (a i)) (h3 : IsUnit (3 : A))
    [Etale (cubeChartCoordinateMap K A r)] :
    let P := CubicRootAlgebra a
    ∃ b₀ : Module.Basis (Fin 3) A Ω[A⁄K], ∃ b₁ : Module.Basis (Fin 3) P Ω[P⁄K],
      Associated ((LinearMap.toMatrix (b₀.baseChange P) b₁
        (KaehlerDifferential.mapBaseChange K A P)).det ^ 3)
          ((∏ j : Fin 3, algebraMap A P (a j)) ^ 2) := by
  let P := CubicRootAlgebra a
  obtain ⟨b₀, b₁, h⟩ := mixedChartCotangent_cubed_determinantIdeal K A a r J hr hUnit h3
  refine ⟨b₀, b₁, Ideal.span_singleton_eq_span_singleton.mp ?_⟩
  rw [← Ideal.span_singleton_pow, h, ← Ideal.span_singleton_pow, span_singleton_finset_prod,
    Finset.prod_pow]
  let I (j : Fin 3) : Ideal P := Ideal.span {algebraMap A P (a j)}
  have hJ : (∏ j ∈ J, Ideal.span ({algebraMap A P (r j)} : Set P) ^ 2) =
      ∏ j ∈ J, I j ^ 2 := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [hr j hj]
  rw [hJ]
  apply Finset.prod_subset (Finset.subset_univ J)
  intro j _ hj
  have hSpan : I j = 1 := by
    rw [Ideal.one_eq_top]
    exact Ideal.span_singleton_eq_top.mpr ((hUnit j hj).map (algebraMap A P))
  rw [hSpan, one_pow]

end

end Uniruledness.AbelianCover
