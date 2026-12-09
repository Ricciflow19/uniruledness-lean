import Uniruledness.AbelianCover.CubeChartCotangent

/-!
# Cotangent ramification in transverse cubic coordinates
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential TensorProduct

universe u

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The cotangent pullback remains diagonal in any system of differential
bases whose coordinates satisfy the transverse cubic relations. -/
theorem cubicCotangentInCoordinates_matrix
    (J : Finset (Fin 3)) (r : Fin 3 → A) (w : Fin 3 → B)
    (a : Module.Basis (Fin 3) A Ω[A⁄k]) (b : Module.Basis (Fin 3) B Ω[B⁄k])
    (ha : ∀ j, a j = D k A (r j)) (hb : ∀ j, b j = D k B (w j))
    (h : ∀ j, algebraMap A B (r j) = if j ∈ J then w j ^ 3 else w j) :
    LinearMap.toMatrix (a.baseChange B) b (KaehlerDifferential.mapBaseChange k A B) =
      Matrix.diagonal (fun j => if j ∈ J then (3 : B) * w j ^ 2 else 1) := by
  classical
  let c (j : Fin 3) := if j ∈ J then (3 : B) * w j ^ 2 else 1
  have hD (j : Fin 3) : KaehlerDifferential.map k k A B (a j) = c j • b j := by
    rw [ha, hb, KaehlerDifferential.map_D, h]
    by_cases hj : j ∈ J
    · simp only [c, hj, ↓reduceIte]
      rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul B, smul_smul]
      rfl
    · simp [c, hj]
  apply Matrix.ext
  intro i j
  rw [LinearMap.toMatrix_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul]
  change b.repr (KaehlerDifferential.map k k A B (a j)) i = Matrix.diagonal c i j
  rw [hD, map_smul, Finsupp.smul_apply, Module.Basis.repr_self]
  by_cases hij : i = j
  · subst j
    simp
  · simp [Matrix.diagonal_apply, hij, Ne.symm hij]

set_option maxHeartbeats 1500000 in
/-- The determinant of the actual cotangent pullback has the same principal
ramification ideal on a transverse étale chart as in the polynomial model. -/
theorem cubicCotangentInCoordinates_determinantIdeal
    (J : Finset (Fin 3)) (r : Fin 3 → A) (w : Fin 3 → B)
    (a : Module.Basis (Fin 3) A Ω[A⁄k]) (b : Module.Basis (Fin 3) B Ω[B⁄k])
    (ha : ∀ j, a j = D k A (r j)) (hb : ∀ j, b j = D k B (w j))
    (h : ∀ j, algebraMap A B (r j) = if j ∈ J then w j ^ 3 else w j)
    (hThree : IsUnit (3 : B)) :
    Ideal.span ({(LinearMap.toMatrix (a.baseChange B) b
      (KaehlerDifferential.mapBaseChange k A B)).det} : Set B) =
      ∏ j ∈ J, Ideal.span ({w j} : Set B) ^ 2 := by
  rw [cubicCotangentInCoordinates_matrix J r w a b ha hb h, Matrix.det_diagonal]
  have hFilter : Finset.univ.filter (fun i => i ∈ J) = J := by ext i; simp
  rw [← Finset.prod_filter, hFilter]
  clear h hFilter
  classical
  induction J using Finset.induction_on with
  | empty => simp [Ideal.span_singleton_eq_top]
  | insert j J hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, ← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_left_unit hThree, ih, Ideal.span_singleton_pow]

end Uniruledness.AbelianCover
