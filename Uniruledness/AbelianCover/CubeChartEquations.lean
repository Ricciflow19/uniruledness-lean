import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Basic
import Uniruledness.AbelianCover.CubeChart

/-!
# Coordinate root equations as the base change of the cubic chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

noncomputable section

universe u

variable {A : Type u} [CommRing A]

private def chartPower {T : Type*} [Monoid T] (B : Finset (Fin 3)) (i : Fin 3) (x : T) : T :=
  if i ∈ B then x ^ 3 else x

private theorem map_chartPower {T T' : Type*} [Monoid T] [Monoid T']
    {F : Type*} [FunLike F T T'] [MonoidHomClass F T T'] (f : F)
    (B : Finset (Fin 3)) (i : Fin 3) (x : T) :
    f (chartPower B i x) = chartPower B i (f x) := by
  by_cases h : i ∈ B <;> simp [chartPower, h]

/-- The chosen coordinates have cubic equations and the remaining coordinates are unchanged. -/
def cubeChartRelation (r : Fin 3 → A) (B : Finset (Fin 3)) (i : Fin 3) : CubeChartRing A :=
  chartPower B i (MvPolynomial.X i) - MvPolynomial.C (r i)

abbrev CubeChartEquationAlgebra (r : Fin 3 → A) (B : Finset (Fin 3)) :=
  CubeChartRing A ⧸ Ideal.span (Set.range (cubeChartRelation r B))

private theorem aeval_cubeChartRelation {T : Type u} [CommRing T] [Algebra A T]
    (r : Fin 3 → A) (B : Finset (Fin 3)) (t : Fin 3 → T) (i : Fin 3) :
    MvPolynomial.aeval t (cubeChartRelation r B i) =
      chartPower B i (t i) - algebraMap A T (r i) := by
  rw [cubeChartRelation, map_sub, map_chartPower, MvPolynomial.aeval_X, MvPolynomial.aeval_C]

/-- The image of a variable in the coordinate equation algebra. -/
def cubeChartRoot (r : Fin 3 → A) (B : Finset (Fin 3)) (i : Fin 3) :
    CubeChartEquationAlgebra r B :=
  Ideal.Quotient.mkₐ A _ (MvPolynomial.X i)

theorem cubeChartRoot_equation (r : Fin 3 → A) (B : Finset (Fin 3)) (i : Fin 3) :
    chartPower B i (cubeChartRoot r B i) = algebraMap A (CubeChartEquationAlgebra r B) (r i) := by
  let q : CubeChartRing A →ₐ[A] CubeChartEquationAlgebra r B := Ideal.Quotient.mkₐ A _
  have hq : q = MvPolynomial.aeval (cubeChartRoot r B) := MvPolynomial.aeval_unique q
  have he : q (cubeChartRelation r B i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  rw [hq, aeval_cubeChartRelation] at he
  exact sub_eq_zero.mp he

/-- The map from the coordinate equation algebra determined by a solution. -/
def cubeChartEquationLift {T : Type u} [CommRing T] [Algebra A T]
    (r : Fin 3 → A) (B : Finset (Fin 3)) (t : Fin 3 → T)
    (ht : ∀ i, chartPower B i (t i) = algebraMap A T (r i)) :
    CubeChartEquationAlgebra r B →ₐ[A] T :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval t) fun _ hp => by
    have h : Ideal.span (Set.range (cubeChartRelation r B)) ≤
        RingHom.ker (MvPolynomial.aeval t).toRingHom := Ideal.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      apply RingHom.mem_ker.mpr
      change MvPolynomial.aeval t (cubeChartRelation r B i) = 0
      rw [aeval_cubeChartRelation]
      exact sub_eq_zero.mpr (ht i))
    exact RingHom.mem_ker.mp (h hp)

@[simp]
theorem cubeChartEquationLift_root {T : Type u} [CommRing T] [Algebra A T]
    (r : Fin 3 → A) (B : Finset (Fin 3)) (t : Fin 3 → T)
    (ht : ∀ i, chartPower B i (t i) = algebraMap A T (r i)) (i : Fin 3) :
    cubeChartEquationLift r B t ht (cubeChartRoot r B i) = t i := by
  change ((cubeChartEquationLift r B t ht).comp (Ideal.Quotient.mkₐ A _)) (MvPolynomial.X i) = _
  rw [cubeChartEquationLift, Ideal.Quotient.liftₐ_comp, MvPolynomial.aeval_X]

theorem cubeChartEquation_hom_ext {T : Type u} [CommRing T] [Algebra A T]
    {r : Fin 3 → A} {B : Finset (Fin 3)} {f g : CubeChartEquationAlgebra r B →ₐ[A] T}
    (h : ∀ i, f (cubeChartRoot r B i) = g (cubeChartRoot r B i)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  ext i
  exact h i

variable (k : Type u) [CommRing k] [Algebra k A]

/-- The coordinate equation algebra represents the pullback along the affine chart
with coordinate functions `r`. -/
def cubeChartEquationEquivTensor (r : Fin 3 → A) (B : Finset (Fin 3)) :
    letI := (MvPolynomial.aeval r : CubeChartRing k →ₐ[k] A).toRingHom.toAlgebra
    letI := (cubeChartAlgHom k B).toRingHom.toAlgebra
    CubeChartEquationAlgebra r B ≃ₐ[A] A ⊗[CubeChartRing k] CubeChartRing k := by
  let P := CubeChartRing k
  let q := CubeChartEquationAlgebra r B
  let v : P →ₐ[k] A := MvPolynomial.aeval r
  let c : P →ₐ[k] P := cubeChartAlgHom k B
  let _ : Algebra P A := v.toRingHom.toAlgebra
  let _ : Algebra P P := c.toRingHom.toAlgebra
  let T := A ⊗[P] P
  let _ : IsScalarTower k A T := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsScalarTower k P T := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap A T (algebraMap k A a) = algebraMap A T (v (algebraMap k P a))
    rw [v.commutes]
  let j : P →ₐ[P] T := Algebra.TensorProduct.includeRight
  let t : Fin 3 → T := fun i => j (MvPolynomial.X i)
  have hc (i : Fin 3) : c (MvPolynomial.X i) = chartPower B i (MvPolynomial.X i) :=
    MvPolynomial.aeval_X _ _
  have ht (i : Fin 3) : chartPower B i (t i) = algebraMap A T (r i) := by
    have h := RingHom.congr_fun
      (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := P) (A := A) (B := P))
      (MvPolynomial.X i)
    change algebraMap A T (v (MvPolynomial.X i)) = j (c (MvPolynomial.X i)) at h
    rw [hc, map_chartPower, MvPolynomial.aeval_X] at h
    exact h.symm
  let f := cubeChartEquationLift r B t ht
  let _ : Algebra P q := ((algebraMap A q).comp v.toRingHom).toAlgebra
  let _ : IsScalarTower P A q := IsScalarTower.of_algebraMap_eq' rfl
  let w : P →ₐ[k] q := MvPolynomial.aeval (cubeChartRoot r B)
  have hw : w.comp c = ((Algebra.ofId A q).restrictScalars k).comp v := by
    ext i
    change w (c (MvPolynomial.X i)) = algebraMap A q (v (MvPolynomial.X i))
    rw [hc, map_chartPower, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact cubeChartRoot_equation r B i
  let w' : P →ₐ[P] q :=
    { w.toRingHom with commutes' := fun p => AlgHom.congr_fun hw p }
  let g : T →ₐ[A] q := (AlgHom.liftEquiv P A P q) w'
  have hg (p : P) : g (j p) = w p := by
    change AlgHom.liftEquiv P A P q w' ((1 : A) ⊗ₜ[P] p) = _
    rw [AlgHom.liftEquiv_tmul, one_smul]
    rfl
  have hgf : g.comp f = AlgHom.id A q := by
    apply cubeChartEquation_hom_ext
    intro i
    change g (f (cubeChartRoot r B i)) = cubeChartRoot r B i
    rw [cubeChartEquationLift_root]
    exact (hg (MvPolynomial.X i)).trans (MvPolynomial.aeval_X _ _)
  have hfg : f.comp g = AlgHom.id A T := by
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.toRingHom_injective
    let lhs : P →ₐ[k] T := (f.restrictScalars k).comp w
    let rhs : P →ₐ[k] T := (j.restrictScalars k)
    have hh : lhs = rhs := by
      ext i
      change f (w (MvPolynomial.X i)) = t i
      rw [MvPolynomial.aeval_X, cubeChartEquationLift_root]
    ext p
    change f (g (j p)) = j p
    rw [hg]
    exact AlgHom.congr_fun hh p
  exact AlgEquiv.ofAlgHom f g hfg hgf

end

end Uniruledness.AbelianCover
