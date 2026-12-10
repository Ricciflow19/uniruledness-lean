import Uniruledness.AbelianCover.MixedChartRamification

/-!
# The cubed ramification determinant up to a regular unit
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential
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
    ← Finset.prod_pow]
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
  exact (congrArg (fun L : Ideal P => L ^ (2 : ℕ)) hSpan).trans (one_pow 2)

set_option maxHeartbeats 6300000 in
set_option backward.isDefEq.respectTransparency false in
/-- With the original four equations, the squared branch product still
differs from the cubed cotangent determinant by a unit. -/
theorem mixedChartCotangent_fourBranches_cubed_determinant_associated
    (s : Fin 4 → A) (π : Equiv.Perm (Fin 4)) (v : Aˣ) (hv : s (π 3) = (v : A))
    (r : Fin 3 → A) (J : Finset (Fin 3))
    [IsDomain (CubicRootAlgebra (branchLocalRatio (s ∘ π) v))]
    (hr : ∀ i ∈ J, r i = branchLocalRatio (s ∘ π) v i)
    (hUnit : ∀ i ∉ J, IsUnit (branchLocalRatio (s ∘ π) v i)) (h3 : IsUnit (3 : A))
    [Etale (cubeChartCoordinateMap K A r)] :
    let P := CubicRootAlgebra (branchLocalRatio (s ∘ π) v)
    ∃ b₀ : Module.Basis (Fin 3) A Ω[A⁄K], ∃ b₁ : Module.Basis (Fin 3) P Ω[P⁄K],
      Associated ((LinearMap.toMatrix (b₀.baseChange P) b₁
        (KaehlerDifferential.mapBaseChange K A P)).det ^ 3)
          ((∏ j : Fin 4, algebraMap A P (s j)) ^ 2) := by
  let a := branchLocalRatio (s ∘ π) v
  let P := CubicRootAlgebra a
  obtain ⟨b₀, b₁, h⟩ := mixedChartCotangent_cubed_determinant_associated K A a r J hr hUnit h3
  have hScale (i : Fin 3) : s (π i.castSucc) = (v : A) * a i := by
    change _ = (v : A) * ((↑v⁻¹ : A) * s (π i.castSucc))
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hProduct : (∏ j : Fin 4, s j) = (v : A) ^ 4 * ∏ i : Fin 3, a i := by
    calc
      (∏ j : Fin 4, s j) = ∏ j : Fin 4, s (π j) :=
        (Fintype.prod_equiv π (s ∘ π) s (fun _ => rfl)).symm
      _ = _ := by
        rw [Fin.prod_univ_castSucc, show s (π (Fin.last 3)) = (v : A) from hv]
        simp only [hScale, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring
  refine ⟨b₀, b₁, h.trans ⟨(Units.map (algebraMap A P).toMonoidHom v) ^ 8, ?_⟩⟩
  change ((∏ j : Fin 3, algebraMap A P (a j)) ^ 2) * (algebraMap A P (v : A)) ^ 8 =
    ((∏ j : Fin 4, algebraMap A P (s j)) ^ 2)
  rw [show (∏ j : Fin 4, algebraMap A P (s j)) = algebraMap A P (∏ j : Fin 4, s j) from
      (map_prod (algebraMap A P) s Finset.univ).symm,
    hProduct, map_mul, map_pow, map_prod]
  ring

/-- Dividing a rational frame by associated regular denominators gives
the same cyclic module over the chart ring. -/
theorem principalRationalLattice_eq_of_associated {R F V : Type*}
    [CommRing R] [Field F] [Algebra R F]
    [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower R F V]
    {d e : R} (h : Associated d e) (x : V) :
    Submodule.span R ({(algebraMap R F d)⁻¹ • x} : Set V) =
      Submodule.span R ({(algebraMap R F e)⁻¹ • x} : Set V) := by
  obtain ⟨u, hu⟩ := h
  let w := u.map (algebraMap R F).toMonoidHom
  have hw : algebraMap R F (↑u⁻¹ : R) = (algebraMap R F (u : R))⁻¹ :=
    Units.val_inv_eq_inv_val w
  have hScale : (algebraMap R F e)⁻¹ • x =
      (↑u⁻¹ : R) • ((algebraMap R F d)⁻¹ • x) := by
    rw [← hu, map_mul, mul_inv_rev, ← hw, mul_smul, IsScalarTower.algebraMap_smul F]
  rw [hScale]
  exact (Submodule.span_singleton_smul_eq (u⁻¹).isUnit _).symm

end

end Uniruledness.AbelianCover
