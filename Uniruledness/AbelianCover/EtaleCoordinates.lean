import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.FinitePresentation
import Uniruledness.AbelianCover.CubeChartEquationSmooth

/-!
# An étale coordinate criterion using differentials
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential TensorProduct

universe u

variable (k A : Type u) [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Three functions whose differentials are a basis on a smooth affine scheme
give an étale coordinate map to affine three-space. -/
theorem cubeChartCoordinateMap_etale_of_basis (r : Fin 3 → A)
    (b : Module.Basis (Fin 3) A Ω[A⁄k]) (hb : ∀ i, b i = D k A (r i)) :
    Etale (cubeChartCoordinateMap k A r) := by
  classical
  let P := CubeChartRing k
  let f : P →ₐ[k] A := MvPolynomial.aeval r
  let _ : Algebra P A := f.toRingHom.toAlgebra
  let _ : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq (fun s => (f.commutes s).symm)
  let d := KaehlerDifferential.mvPolynomialBasis k (Fin 3)
  let d' := d.baseChange A
  let m := KaehlerDifferential.mapBaseChange k P A
  let e := d'.equiv b (Equiv.refl (Fin 3))
  have hm : m = e.toLinearMap := by
    apply d'.ext
    intro i
    have he : e (d' i) = b i :=
      Module.Basis.equiv_apply (b := d') (b' := b) (e := Equiv.refl (Fin 3)) (i := i)
    change m (d' i) = e (d' i)
    rw [he]
    change m (d.baseChange A i) = b i
    rw [Module.Basis.baseChange_apply, hb]
    change KaehlerDifferential.mapBaseChange k P A ((1 : A) ⊗ₜ[P] d i) = _
    rw [KaehlerDifferential.mapBaseChange_tmul, one_smul]
    change KaehlerDifferential.map k k P A (KaehlerDifferential.mvPolynomialBasis k (Fin 3) i) = _
    rw [KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D]
    change D k A (f (MvPolynomial.X i)) = _
    exact congrArg (D k A) (MvPolynomial.aeval_X r i)
  have hBij : Function.Bijective m := hm.symm ▸ e.bijective
  have hOmega : Subsingleton Ω[A⁄P] := by
    have hz (x : Ω[A⁄k]) : KaehlerDifferential.map k P A A x = 0 :=
      (KaehlerDifferential.exact_mapBaseChange_map k P A x).mpr (hBij.surjective x)
    refine ⟨fun x y => ?_⟩
    obtain ⟨u, rfl⟩ := KaehlerDifferential.map_surjective k P A x
    obtain ⟨v, rfl⟩ := KaehlerDifferential.map_surjective k P A y
    exact (hz u).trans (hz v).symm
  have hH1 : Subsingleton (Algebra.H1Cotangent P A) := by
    have hz (x : Algebra.H1Cotangent P A) : x = 0 := by
      have hx : m (Algebra.H1Cotangent.δ k P A x) = 0 :=
        (Algebra.H1Cotangent.exact_δ_mapBaseChange k P A _).mpr ⟨x, rfl⟩
      have hδ : Algebra.H1Cotangent.δ k P A x = 0 :=
        hBij.injective (hx.trans (m.map_zero).symm)
      obtain ⟨v, hv⟩ := (Algebra.H1Cotangent.exact_map_δ k P A x).mp hδ
      have hv' : v = 0 := Subsingleton.elim _ _
      rw [hv', map_zero] at hv
      exact hv.symm
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  let _ : Algebra.FormallyEtale P A := ⟨hOmega, hH1⟩
  let _ : Algebra.FiniteType P A := Algebra.FiniteType.of_restrictScalars_finiteType k P A
  let _ : Algebra.FinitePresentation P A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
  exact RingHom.etale_algebraMap.mpr ⟨inferInstance, inferInstance⟩

end Uniruledness.AbelianCover
