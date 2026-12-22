import Uniruledness.AbelianCover.AffinePolynomialGeometricFiberDegree
import Uniruledness.AbelianCover.PolynomialReciprocalGenericRanks
import Uniruledness.AppendixA.PrincipalWeilDivisors

/-!
# Principal degree on a curve with reciprocal finite affine charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  (K S T : Type u) [Field K] [CommRing S] [IsDomain S] [CommRing T] [IsDomain T]
  [Algebra K S] [Algebra (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
  [Module.Finite (Polynomial K) S] [Algebra K T] [Algebra (Polynomial K) T]
  [IsScalarTower K (Polynomial K) T] [Module.Finite (Polynomial K) T]
  (g : X ⟶ Spec (CommRingCat.of K))
  (f : Spec (CommRingCat.of S) ⟶ X) [IsOpenImmersion f]
  (j : Spec (CommRingCat.of T) ⟶ X) [IsOpenImmersion j]

private abbrev leftCoordinate := affineChartFunctionFieldMap f (algebraMap (Polynomial K) S Polynomial.X)
private abbrev rightCoordinate := affineChartFunctionFieldMap j (algebraMap (Polynomial K) T Polynomial.X)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- If an integral Noetherian curve is covered by two finite affine
charts of a rational function and its reciprocal, its principal Weil
divisor has degree zero, including singular curves. -/
theorem reciprocalAffineCurve_principal_degree_zero
    (hS : Function.Injective (algebraMap (Polynomial K) S))
    (hT : Function.Injective (algebraMap (Polynomial K) T))
    (hf : f ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K S)))
    (hj : j ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K T)))
    (hcover : ∀ x : X, x ∈ Set.range f ∨ x ∈ Set.range j)
    (hInv : rightCoordinate K T j = (leftCoordinate K S f)⁻¹) :
    AlgebraicCycle.degree g (rationalFunctionCycle (leftCoordinate K S f)) = 0 := by
  let F := X.functionField
  let i := affineChartFunctionFieldMap f
  let k := affineChartFunctionFieldMap j
  letI : Algebra S F := i.hom.toAlgebra
  letI : Algebra T F := k.hom.toAlgebra
  letI : IsFractionRing S F := affineChartFunctionFieldMap_isFractionRing f
  letI : IsFractionRing T F := affineChartFunctionFieldMap_isFractionRing j
  letI : Algebra K F := (i.hom.comp (algebraMap K S)).toAlgebra
  have hconstants : CommRingCat.ofHom (algebraMap K S) ≫ i =
      CommRingCat.ofHom (algebraMap K T) ≫ k := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, ← hf, ← hj, ← Category.assoc, ← Category.assoc,
      affineChartFunctionFieldMap_fromSpec, affineChartFunctionFieldMap_fromSpec]
  letI : IsScalarTower K S F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower K T F := IsScalarTower.of_algebraMap_eq
    (fun a => congrArg (fun b : CommRingCat.of K ⟶ F => b a) hconstants)
  have hRank := reciprocalPolynomialAlgebra_rank_eq K F S T hS hT hInv
  let v := leftCoordinate K S f
  let u := rightCoordinate K T j
  have htS : algebraMap (Polynomial K) S Polynomial.X ≠ 0 :=
    fun h => Polynomial.X_ne_zero (hS (h.trans (map_zero _).symm))
  have htT : algebraMap (Polynomial K) T Polynomial.X ≠ 0 :=
    fun h => Polynomial.X_ne_zero (hT (h.trans (map_zero _).symm))
  have hInv' : v = u⁻¹ := by rw [show u = v⁻¹ from hInv, inv_inv]
  have hnegS (x : X) (hx : x ∉ Set.range f) : Scheme.ord v x ≤ 0 := by
    obtain ⟨p, rfl⟩ := (hcover x).resolve_left hx
    rw [hInv', Scheme.ord_inv]
    exact neg_nonpos.mpr (affineChartFunctionFieldMap_order_nonneg j p _ htT)
  have hnegT (x : X) (hx : x ∉ Set.range j) : Scheme.ord u x ≤ 0 := by
    obtain ⟨p, rfl⟩ := (hcover x).resolve_right hx
    rw [show u = v⁻¹ from hInv, Scheme.ord_inv]
    exact neg_nonpos.mpr (affineChartFunctionFieldMap_order_nonneg f p _ htS)
  have hSpos : (∑ᶠ x : X, (g.residueDegree x : ℤ) * max (Scheme.ord v x) 0) =
      (Module.finrank (Polynomial K) S : ℤ) := by
    simpa only [Polynomial.C_0, sub_zero, v, leftCoordinate] using
      affinePolynomial_positiveOrder_sum_eq_rank K S g f 0 hS hf
        (by simpa only [Polynomial.C_0, sub_zero, v, leftCoordinate] using hnegS)
  have hTpos : (∑ᶠ x : X, (g.residueDegree x : ℤ) * max (Scheme.ord u x) 0) =
      (Module.finrank (Polynomial K) T : ℤ) := by
    simpa only [Polynomial.C_0, sub_zero, u, rightCoordinate] using
      affinePolynomial_positiveOrder_sum_eq_rank K T g j 0 hT hj
        (by simpa only [Polynomial.C_0, sub_zero, u, rightCoordinate] using hnegT)
  let P (x : X) : ℤ := (g.residueDegree x : ℤ) * max (Scheme.ord v x) 0
  let N (x : X) : ℤ := (g.residueDegree x : ℤ) * max (Scheme.ord u x) 0
  have hp : (Function.support P).Finite := (finite_support_ord v).subset (by
    intro x hx
    by_contra hz
    apply hx
    simp [P, Function.notMem_support.mp hz])
  have hn : (Function.support N).Finite := (finite_support_ord u).subset (by
    intro x hx
    by_contra hz
    apply hx
    simp [N, Function.notMem_support.mp hz])
  have hpoint (x : X) : (g.residueDegree x : ℤ) * Scheme.ord v x = P x - N x := by
    dsimp [P,N]
    rw [show u = v⁻¹ from hInv, Scheme.ord_inv, ← mul_sub]
    congr 1
    omega
  change (∑ᶠ x : X, g.residueDegree x • Scheme.ord v x) = 0
  simp only [nsmul_eq_mul, hpoint]
  rw [finsum_sub_distrib hp hn, show ∑ᶠ x, P x = _ from hSpos,
    show ∑ᶠ x, N x = _ from hTpos, hRank, sub_self]

end

end Uniruledness.AbelianCover
