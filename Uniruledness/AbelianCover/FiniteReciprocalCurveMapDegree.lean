import Uniruledness.AbelianCover.FiniteDominantAffineCharts
import Uniruledness.AbelianCover.ReciprocalAffineCurvePrincipalDegree

/-!
# Principal degree for a finite dominant map to a reciprocal affine-line cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f] [IsDominant f] (K : Type u) [Field K]
  (g : Y ⟶ Spec (CommRingCat.of K))
  (i j : Spec (CommRingCat.of (Polynomial K)) ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a finite dominant morphism to a scheme covered by two affine
lines with reciprocal coordinates, the pullback of their rational
coordinate has principal divisor of degree zero on the source. -/
theorem finiteReciprocalCurveMap_principal_degree_zero
    (hi : i ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))))
    (hj : j ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))))
    (hcover : ∀ y : Y, y ∈ Set.range i ∨ y ∈ Set.range j)
    (hInv : affineChartFunctionFieldMap j Polynomial.X =
      (affineChartFunctionFieldMap i Polynomial.X)⁻¹) :
    AlgebraicCycle.degree (f ≫ g)
      (rationalFunctionCycle (dominantFunctionFieldMap f (affineChartFunctionFieldMap i Polynomial.X))) = 0 := by
  let S := finiteChartSourceRing f i
  let T := finiteChartSourceRing f j
  let k := finiteChartSourceInclusion f i
  let l := finiteChartSourceInclusion f j
  let r := finiteChartRingMap f i
  let s := finiteChartRingMap f j
  letI : IsDomain S := finiteChartSourceRing_isDomain f i
  letI : IsDomain T := finiteChartSourceRing_isDomain f j
  letI : Algebra (Polynomial K) S := r.hom.toAlgebra
  letI : Algebra (Polynomial K) T := s.hom.toAlgebra
  letI : Algebra K S := (r.hom.comp (algebraMap K (Polynomial K))).toAlgebra
  letI : Algebra K T := (s.hom.comp (algebraMap K (Polynomial K))).toAlgebra
  letI : IsScalarTower K (Polynomial K) S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower K (Polynomial K) T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Module.Finite (Polynomial K) S := RingHom.finite_algebraMap.mp (finiteChartRingMap_finite f i)
  letI : Module.Finite (Polynomial K) T := RingHom.finite_algebraMap.mp (finiteChartRingMap_finite f j)
  have hSbase : k ≫ (f ≫ g) = Spec.map (CommRingCat.ofHom (algebraMap K S)) := by
    rw [← Category.assoc, show k ≫ f = Spec.map r ≫ i from finiteChartSourceInclusion_comp f i,
      Category.assoc, hi, ← Spec.map_comp]
    rfl
  have hTbase : l ≫ (f ≫ g) = Spec.map (CommRingCat.ofHom (algebraMap K T)) := by
    rw [← Category.assoc, show l ≫ f = Spec.map s ≫ j from finiteChartSourceInclusion_comp f j,
      Category.assoc, hj, ← Spec.map_comp]
    rfl
  have hXcover (x : X) : x ∈ Set.range k ∨ x ∈ Set.range l := by
    rw [show Set.range k = (f ⁻¹ᵁ finiteChartTargetOpen i : X.Opens) from
      finiteChartSourceInclusion_range f i,
      show Set.range l = (f ⁻¹ᵁ finiteChartTargetOpen j : X.Opens) from
      finiteChartSourceInclusion_range f j]
    rcases hcover (f x) with ⟨p, hp⟩ | ⟨p, hp⟩
    · exact Or.inl ⟨p, trivial, hp⟩
    · exact Or.inr ⟨p, trivial, hp⟩
  have hSc : affineChartFunctionFieldMap k (algebraMap (Polynomial K) S Polynomial.X) =
      dominantFunctionFieldMap f (affineChartFunctionFieldMap i Polynomial.X) :=
    congrArg (fun m : CommRingCat.of (Polynomial K) ⟶ X.functionField => m Polynomial.X)
      (finiteChartFunctionFieldMap f i)
  have hTc : affineChartFunctionFieldMap l (algebraMap (Polynomial K) T Polynomial.X) =
      dominantFunctionFieldMap f (affineChartFunctionFieldMap j Polynomial.X) :=
    congrArg (fun m : CommRingCat.of (Polynomial K) ⟶ X.functionField => m Polynomial.X)
      (finiteChartFunctionFieldMap f j)
  have hInvc : affineChartFunctionFieldMap l (algebraMap (Polynomial K) T Polynomial.X) =
      (affineChartFunctionFieldMap k (algebraMap (Polynomial K) S Polynomial.X))⁻¹ := by
    rw [hTc, hSc, hInv]
    exact map_inv₀ (dominantFunctionFieldMap f).hom _
  rw [← hSc]
  exact reciprocalAffineCurve_principal_degree_zero K S T (f ≫ g) k l
    (finiteChartRingMap_injective f i) (finiteChartRingMap_injective f j)
    hSbase hTbase hXcover hInvc

end

end Uniruledness.AbelianCover
