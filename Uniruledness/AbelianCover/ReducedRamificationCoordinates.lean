import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.MvPolynomial.Ideal
import Uniruledness.AbelianCover.AffineQuotientBaseChange
import Uniruledness.AbelianCover.MixedChartRamification

/-!
# Reduced ramification coordinates on the mixed cubic charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct nonZeroDivisors

universe u

noncomputable section

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Étale algebras over a domain are reduced. Flatness embeds them
in their generic fiber, which is reduced over the fraction field. -/
theorem etaleAlgebra_isReduced_of_isDomain (R S : Type*) [CommRing R] [IsDomain R]
    [CommRing S] [Algebra R S] [Algebra.Etale R S] : _root_.IsReduced S := by
  let F := FractionRing R
  let T := S ⊗[R] F
  letI : Algebra F T := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower R F T := Algebra.TensorProduct.right_isScalarTower
  letI : IsLocalization ((nonZeroDivisors R).map (algebraMap R S)) T :=
    (Algebra.isLocalization_iff_isPushout (nonZeroDivisors R) F).mpr
      (inferInstance : Algebra.IsPushout R S F T)
  have h : (nonZeroDivisors R).map (algebraMap R S) ≤ nonZeroDivisors S := by
    rintro _ ⟨r, hr, rfl⟩
    rw [mem_nonZeroDivisors_iff_right]
    intro s hs
    apply (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S) hr)
    simpa [Algebra.smul_def, mul_comm] using hs
  let e : (F ⊗[R] S) ≃ₐ[F] T :=
    { (Algebra.TensorProduct.comm R F S).toRingEquiv with commutes' := fun _ => rfl }
  letI : Algebra.Etale F T := Algebra.Etale.of_equiv e
  letI : _root_.IsReduced T := Algebra.FormallyUnramified.isReduced_of_field F T
  exact isReduced_of_injective (algebraMap S T) (IsLocalization.injective T h)

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse image of an integral closed affine subscheme by an
étale morphism is reduced. -/
theorem affineEtale_primeQuotient_isReduced {R S : CommRingCat.{u}} (f : R ⟶ S)
    [Etale (Spec.map f)] (I : Ideal R) [I.IsPrime] :
    _root_.IsReduced (S ⧸ I.map f.hom) := by
  let A := R ⧸ I
  let B := S ⧸ I.map f.hom
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let e := affineQuotientPullbackIso f I
  let g := e.hom ≫ pullback.snd (Spec.map f) q
  letI : Etale g := inferInstanceAs (Etale (e.hom ≫ pullback.snd (Spec.map f) q))
  let h : CommRingCat.of A ⟶ CommRingCat.of B := Spec.preimage g
  have hh : h.hom.Etale := by
    apply (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    change Etale (Spec.map (Spec.preimage g))
    rw [Spec.map_preimage]
    exact ‹Etale g›
  letI : Algebra A B := h.hom.toAlgebra
  letI : Algebra.Etale A B := RingHom.etale_algebraMap.mp hh
  exact etaleAlgebra_isReduced_of_isDomain A B

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pulled-back equation of an active branch is the cube of a
reduced principal ideal in the mixed normalization chart. -/
theorem mixedChart_activeRoot_reducedIdeal (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    (a r : Fin 3 → A) (J : Finset (Fin 3)) (hr : ∀ i ∈ J, r i = a i)
    (hUnit : ∀ i ∉ J, IsUnit (a i)) (h3 : IsUnit (3 : A))
    [Etale (cubeChartCoordinateMap k A r)] (j : Fin 3) (hj : j ∈ J) :
    let B := CubicRootAlgebra a
    let I : Ideal B := Ideal.span {cubicRoot a j}
    I.IsRadical ∧ Ideal.span {algebraMap A B (r j)} = I ^ 3 ∧
      (Ideal.span ({algebraMap A B (r j)} : Set B)).radical = I := by
  let P := CubeChartRing k
  let B := CubicRootAlgebra a
  let w := mixedChartAffineCoordinates A a r J
  let f := CommRingCat.ofHom (MvPolynomial.aeval w : P →ₐ[k] B).toRingHom
  let V : Ideal P := Ideal.span {MvPolynomial.X j}
  let I : Ideal B := Ideal.span {cubicRoot a j}
  have he := mixedChartToAffineSpace_etale k A a r J hr hUnit h3
  rw [mixedChartToAffineSpace_eq_coordinateMap] at he
  letI : Etale (Spec.map f) := he
  letI : V.IsPrime := by
    simpa only [V, Set.image_singleton] using
      (MvPolynomial.span_X_image_isPrime (R := k) ({j} : Set (Fin 3)))
  have hMap : V.map f.hom = I := by
    change Ideal.map f.hom (Ideal.span {MvPolynomial.X j}) = I
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {(MvPolynomial.aeval w : P →ₐ[k] B) (MvPolynomial.X j)} = I
    rw [MvPolynomial.aeval_X, show w j = cubicRoot a j by simp [w, mixedChartAffineCoordinates, hj]]
  letI : _root_.IsReduced (B ⧸ I) := hMap ▸ affineEtale_primeQuotient_isReduced f V
  have hRad : I.IsRadical := by
    rintro x ⟨n, hn⟩
    let y : B ⧸ I := Ideal.Quotient.mk I x
    have hy : IsNilpotent y := by
      refine ⟨n, ?_⟩
      change (Ideal.Quotient.mk I x) ^ n = 0
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hn
    exact Ideal.Quotient.eq_zero_iff_mem.mp (_root_.IsReduced.eq_zero y hy)
  have hCube : Ideal.span {algebraMap A B (r j)} = I ^ 3 := by
    change Ideal.span {algebraMap A B (r j)} = (Ideal.span {cubicRoot a j}) ^ 3
    rw [Ideal.span_singleton_pow, cubicRoot_cube, hr j hj]
  exact ⟨hRad, hCube, by rw [hCube, Ideal.radical_pow _ (by decide : (3 : ℕ) ≠ 0), hRad.radical]⟩

end

end Uniruledness.AbelianCover
