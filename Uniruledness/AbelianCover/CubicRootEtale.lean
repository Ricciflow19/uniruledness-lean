import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# The algebra adjoining several cube roots
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {R ι : Type*} [CommRing R]

def cubicRootRelation (b : ι → R) (i : ι) : MvPolynomial ι R :=
  MvPolynomial.X i ^ 3 - MvPolynomial.C (b i)

abbrev CubicRootAlgebra (b : ι → R) :=
  MvPolynomial ι R ⧸ Ideal.span (Set.range (cubicRootRelation b))

def cubicRoot (b : ι → R) (i : ι) : CubicRootAlgebra b :=
  Ideal.Quotient.mkₐ R _ (MvPolynomial.X i)

theorem cubicRoot_cube (b : ι → R) (i : ι) :
    cubicRoot b i ^ 3 = algebraMap R (CubicRootAlgebra b) (b i) := by
  let I := Ideal.span (Set.range (cubicRootRelation b))
  let q : MvPolynomial ι R →ₐ[R] CubicRootAlgebra b := Ideal.Quotient.mkₐ R I
  have h : q (cubicRootRelation b i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  rw [cubicRootRelation, map_sub, map_pow] at h
  change q (MvPolynomial.X i) ^ 3 - q (algebraMap R (MvPolynomial ι R) (b i)) = 0 at h
  rw [q.commutes] at h
  exact sub_eq_zero.mp h

/-- A compatible family of cube roots gives a map out of the cubic root algebra. -/
def cubicRootLift {S : Type*} [CommRing S] [Algebra R S]
    (b : ι → R) (t : ι → S) (ht : ∀ i, t i ^ 3 = algebraMap R S (b i)) :
    CubicRootAlgebra b →ₐ[R] S :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval t) (by
    have h : Ideal.span (Set.range (cubicRootRelation b)) ≤
        RingHom.ker (MvPolynomial.aeval t).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      apply RingHom.mem_ker.mpr
      change MvPolynomial.aeval t (cubicRootRelation b i) = 0
      simp [cubicRootRelation, ht i]
    exact fun _ hx => RingHom.mem_ker.mp (h hx))

@[simp]
theorem cubicRootLift_root {S : Type*} [CommRing S] [Algebra R S]
    (b : ι → R) (t : ι → S) (ht : ∀ i, t i ^ 3 = algebraMap R S (b i)) (i : ι) :
    cubicRootLift b t ht (cubicRoot b i) = t i := by
  let I := Ideal.span (Set.range (cubicRootRelation b))
  have h : (cubicRootLift b t ht).comp (Ideal.Quotient.mkₐ R I) = MvPolynomial.aeval t := by
    unfold cubicRootLift
    exact Ideal.Quotient.liftₐ_comp _ _ _
  exact (AlgHom.congr_fun h (MvPolynomial.X i)).trans (MvPolynomial.aeval_X _ _)

theorem cubicRootHom_ext {S : Type*} [CommRing S] [Algebra R S] {b : ι → R}
    {f g : CubicRootAlgebra b →ₐ[R] S}
    (h : ∀ i, f (cubicRoot b i) = g (cubicRoot b i)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  ext i
  exact h i

set_option backward.isDefEq.respectTransparency false in
/-- A finite family of cube roots of units gives an étale algebra if 3 is a unit.
The Jacobian is diagonal with an invertible entry for each root. -/
theorem cubicRootAlgebra_etale [Fintype ι] (b : ι → R) (hb : ∀ i, IsUnit (b i))
    (h3 : IsUnit (3 : R)) : Algebra.Etale R (CubicRootAlgebra b) := by
  classical
  let S := CubicRootAlgebra b
  let I := Ideal.span (Set.range (cubicRootRelation b))
  let q : MvPolynomial ι R →ₐ[R] S := Ideal.Quotient.mkₐ R I
  let P : Algebra.PreSubmersivePresentation R S ι ι :=
    { __ := Algebra.Generators.ofAlgHom q (Ideal.Quotient.mkₐ_surjective R I)
      relation := cubicRootRelation b
      span_range_relation_eq_ker := by
        rw [Algebra.Generators.ker_ofAlgHom]
        exact (Ideal.Quotient.mkₐ_ker R I).symm
      map := id
      map_inj := Function.injective_id }
  let d (i : ι) : MvPolynomial ι R := 3 * MvPolynomial.X i ^ 2
  have hm : P.jacobiMatrix = Matrix.diagonal d := by
    apply Matrix.ext
    intro i j
    rw [P.jacobiMatrix_apply]
    change MvPolynomial.pderiv i (cubicRootRelation b j) = Matrix.diagonal d i j
    by_cases h : i = j
    · subst j
      simp [cubicRootRelation, d]
    · simp [cubicRootRelation, h, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X_of_ne (Ne.symm h)]
  have hJ : IsUnit P.jacobian := by
    rw [P.jacobian_eq_jacobiMatrix_det, hm, Matrix.det_diagonal]
    rw [P.toPresentation.toGenerators.algebraMap_apply]
    change IsUnit (MvPolynomial.aeval (q ∘ MvPolynomial.X) (∏ i, d i))
    have hEval : MvPolynomial.aeval (q ∘ MvPolynomial.X) = q := (MvPolynomial.aeval_unique q).symm
    rw [hEval, map_prod]
    refine Finset.prod_induction (fun i => q (d i)) IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one ?_
    intro i _
    have hr : IsUnit (cubicRoot b i) := by
      apply (isUnit_pow_iff (by decide : (3 : ℕ) ≠ 0)).mp
      rw [cubicRoot_cube]
      exact (hb i).map (algebraMap R S)
    change IsUnit (q (3 * MvPolynomial.X i ^ 2))
    rw [map_mul, map_pow]
    have hThree : q (3 : MvPolynomial ι R) = algebraMap R S (3 : R) :=
      (map_natCast q 3).trans (map_natCast (algebraMap R S) 3).symm
    rw [hThree]
    exact (h3.map (algebraMap R S)).mul (hr.pow 2)
  let Q : Algebra.SubmersivePresentation R S ι ι := ⟨P, hJ⟩
  let _ := Q.isStandardSmoothOfRelativeDimension (n := 0) (Nat.sub_self _)
  infer_instance

end

end Uniruledness.AbelianCover
