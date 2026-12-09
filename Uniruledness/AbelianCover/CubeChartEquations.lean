import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Uniruledness.AbelianCover.CubeChart

/-!
# Coordinate root equations as the base change of the cubic chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

universe u

variable {A : Type u} [CommRing A]

/-- Cube a coordinate if it is among the chosen branch coordinates. -/
def cubeChartPower {T : Type*} [Monoid T] (B : Finset (Fin 3)) (i : Fin 3) (x : T) : T :=
  if i ∈ B then x ^ 3 else x

private theorem map_cubeChartPower {T T' : Type*} [Monoid T] [Monoid T']
    {F : Type*} [FunLike F T T'] [MonoidHomClass F T T'] (f : F)
    (B : Finset (Fin 3)) (i : Fin 3) (x : T) :
    f (cubeChartPower B i x) = cubeChartPower B i (f x) := by
  by_cases h : i ∈ B <;> simp [cubeChartPower, h]

/-- The chosen coordinates have cubic equations and the remaining coordinates are unchanged. -/
def cubeChartRelation (r : Fin 3 → A) (B : Finset (Fin 3)) (i : Fin 3) : CubeChartRing A :=
  cubeChartPower B i (MvPolynomial.X i) - MvPolynomial.C (r i)

theorem cubeChartRelation_univ (r : Fin 3 → A) (i : Fin 3) :
    cubeChartRelation r Finset.univ i = MvPolynomial.X i ^ 3 - MvPolynomial.C (r i) := by
  simp [cubeChartRelation, cubeChartPower]

abbrev CubeChartEquationAlgebra (r : Fin 3 → A) (B : Finset (Fin 3)) :=
  CubeChartRing A ⧸ Ideal.span (Set.range (cubeChartRelation r B))

private theorem aeval_cubeChartRelation {T : Type u} [CommRing T] [Algebra A T]
    (r : Fin 3 → A) (B : Finset (Fin 3)) (t : Fin 3 → T) (i : Fin 3) :
    MvPolynomial.aeval t (cubeChartRelation r B i) =
      cubeChartPower B i (t i) - algebraMap A T (r i) := by
  rw [cubeChartRelation, map_sub, map_cubeChartPower, MvPolynomial.aeval_X, MvPolynomial.aeval_C]

/-- The image of a variable in the coordinate equation algebra. -/
def cubeChartRoot (r : Fin 3 → A) (B : Finset (Fin 3)) (i : Fin 3) :
    CubeChartEquationAlgebra r B :=
  Ideal.Quotient.mkₐ A _ (MvPolynomial.X i)

theorem cubeChartRoot_equation (r : Fin 3 → A) (B : Finset (Fin 3)) (i : Fin 3) :
    cubeChartPower B i (cubeChartRoot r B i) = algebraMap A (CubeChartEquationAlgebra r B) (r i) := by
  let q : CubeChartRing A →ₐ[A] CubeChartEquationAlgebra r B := Ideal.Quotient.mkₐ A _
  have hq : q = MvPolynomial.aeval (cubeChartRoot r B) := MvPolynomial.aeval_unique q
  have he : q (cubeChartRelation r B i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  rw [hq, aeval_cubeChartRelation] at he
  exact sub_eq_zero.mp he

/-- The map from the coordinate equation algebra determined by a solution. -/
def cubeChartEquationLift {T : Type u} [CommRing T] [Algebra A T]
    (r : Fin 3 → A) (B : Finset (Fin 3)) (t : Fin 3 → T)
    (ht : ∀ i, cubeChartPower B i (t i) = algebraMap A T (r i)) :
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
    (ht : ∀ i, cubeChartPower B i (t i) = algebraMap A T (r i)) (i : Fin 3) :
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

/-- The polynomial coordinate map of the given affine chart. -/
def cubeChartCoordinateRingHom (r : Fin 3 → A) :
    CommRingCat.of (CubeChartRing k) ⟶ CommRingCat.of A :=
  CommRingCat.ofHom (MvPolynomial.aeval r : CubeChartRing k →ₐ[k] A).toRingHom

/-- The polynomial map that cubes the selected coordinates. -/
def cubeChartPowerRingHom (B : Finset (Fin 3)) :
    CommRingCat.of (CubeChartRing k) ⟶ CommRingCat.of (CubeChartRing k) :=
  CommRingCat.ofHom (cubeChartAlgHom k B).toRingHom

set_option backward.isDefEq.respectTransparency false in
/-- The coordinate equation algebra is the pushout of the chart and power maps. -/
def cubeChartEquationIsoPushout (r : Fin 3 → A) (B : Finset (Fin 3)) :
    CommRingCat.of (CubeChartEquationAlgebra r B) ≅
      pushout (cubeChartCoordinateRingHom k r) (cubeChartPowerRingHom k B) := by
  let P := CommRingCat.of (CubeChartRing k)
  let Q := CommRingCat.of (CubeChartEquationAlgebra r B)
  let v := cubeChartCoordinateRingHom k r
  let c := cubeChartPowerRingHom k B
  let T := pushout v c
  let iA : CommRingCat.of A ⟶ T := pushout.inl v c
  let iP : P ⟶ T := pushout.inr v c
  let _ : Algebra A T := iA.hom.toAlgebra
  let _ : Algebra k T := (iA.hom.comp (algebraMap k A)).toAlgebra
  let _ : IsScalarTower k A T := IsScalarTower.of_algebraMap_eq' rfl
  let t : Fin 3 → T := fun i => iP (MvPolynomial.X i)
  have hc (i : Fin 3) : c (MvPolynomial.X i) = cubeChartPower B i (MvPolynomial.X i) :=
    MvPolynomial.aeval_X _ _
  have hv (i : Fin 3) : v (MvPolynomial.X i) = r i := MvPolynomial.aeval_X _ _
  have ht (i : Fin 3) : cubeChartPower B i (t i) = algebraMap A T (r i) := by
    have h := congrArg (fun j : P ⟶ T => j (MvPolynomial.X i)) (pushout.condition (f := v) (g := c))
    change iA (v (MvPolynomial.X i)) = iP (c (MvPolynomial.X i)) at h
    rw [hv, hc, map_cubeChartPower] at h
    exact h.symm
  let f : CubeChartEquationAlgebra r B →ₐ[A] T := cubeChartEquationLift r B t ht
  let j : CubeChartRing k →ₐ[k] T :=
    { iP.hom with
      commutes' := fun x => by
        have h := congrArg (fun j : P ⟶ T => j (algebraMap k (CubeChartRing k) x))
          (pushout.condition (f := v) (g := c))
        change iA (v (algebraMap k (CubeChartRing k) x)) =
          iP (c (algebraMap k (CubeChartRing k) x)) at h
        rw [show v (algebraMap k (CubeChartRing k) x) = algebraMap k A x from
          (MvPolynomial.aeval r : CubeChartRing k →ₐ[k] A).commutes x,
          show c (algebraMap k (CubeChartRing k) x) = algebraMap k (CubeChartRing k) x from
            (cubeChartAlgHom k B).commutes x] at h
        exact h.symm }
  let w : CubeChartRing k →ₐ[k] Q := MvPolynomial.aeval (cubeChartRoot r B)
  let aQ : CommRingCat.of A ⟶ Q := CommRingCat.ofHom (algebraMap A Q)
  let wQ : P ⟶ Q := CommRingCat.ofHom w.toRingHom
  have hw : ((Algebra.ofId A Q).restrictScalars k).comp
      (MvPolynomial.aeval r : CubeChartRing k →ₐ[k] A) = w.comp (cubeChartAlgHom k B) := by
    ext i
    change algebraMap A Q (v (MvPolynomial.X i)) = w (c (MvPolynomial.X i))
    rw [hv, hc, map_cubeChartPower, MvPolynomial.aeval_X]
    exact (cubeChartRoot_equation r B i).symm
  have hSquare : v ≫ aQ = c ≫ wQ :=
    CommRingCat.hom_ext (RingHom.ext (fun p => AlgHom.congr_fun hw p))
  let g : T ⟶ Q := pushout.desc aQ wQ hSquare
  have hgA : iA ≫ g = aQ := pushout.inl_desc _ _ _
  have hgP : iP ≫ g = wQ := pushout.inr_desc _ _ _
  let gA : T →ₐ[A] Q :=
    { g.hom with
      commutes' := fun a => congrArg (fun h : CommRingCat.of A ⟶ Q => h a) hgA }
  have hgf : gA.comp f = AlgHom.id A (CubeChartEquationAlgebra r B) := by
    apply cubeChartEquation_hom_ext
    intro i
    change g (f (cubeChartRoot r B i)) = _
    rw [cubeChartEquationLift_root]
    exact (congrArg (fun h : P ⟶ Q => h (MvPolynomial.X i)) hgP).trans
      (MvPolynomial.aeval_X _ _)
  let fQ : Q ⟶ T := CommRingCat.ofHom f.toRingHom
  refine ⟨fQ, g, ?_, ?_⟩
  · exact CommRingCat.hom_ext (RingHom.ext (fun x => AlgHom.congr_fun hgf x))
  · apply pushout.hom_ext
    · rw [← Category.assoc, hgA, Category.comp_id]
      exact CommRingCat.hom_ext (RingHom.ext f.commutes)
    · rw [← Category.assoc, hgP, Category.comp_id]
      have hh : (f.restrictScalars k).comp w = j := by
        ext i
        change f (w (MvPolynomial.X i)) = t i
        rw [MvPolynomial.aeval_X, cubeChartEquationLift_root]
      exact CommRingCat.hom_ext (RingHom.ext (fun x => AlgHom.congr_fun hh x))

theorem cubeChartEquationIsoPushout_inv_inl (r : Fin 3 → A) (B : Finset (Fin 3)) :
    pushout.inl (cubeChartCoordinateRingHom k r) (cubeChartPowerRingHom k B) ≫
      (cubeChartEquationIsoPushout k r B).inv =
        CommRingCat.ofHom (algebraMap A (CubeChartEquationAlgebra r B)) := by
  unfold cubeChartEquationIsoPushout
  exact pushout.inl_desc _ _ _

end

end Uniruledness.AbelianCover
