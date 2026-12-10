import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Uniruledness.AbelianCover.BranchAlgebra

/-!
# The local cubic presentation of the character algebra
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- The equation of the radical of the ratio of a branch section to the fourth section. -/
noncomputable def branchCubicRelation (s : Fin 4 → R) (i : Fin 3) : MvPolynomial (Fin 3) R :=
  MvPolynomial.X i ^ 3 * MvPolynomial.C (s 3) - MvPolynomial.C (s i.castSucc)

/-- The three cubic equations on an open where the fourth branch section is invertible. -/
abbrev BranchCubicQuotient (s : Fin 4 → R) :=
  MvPolynomial (Fin 3) R ⧸ Ideal.span (Set.range (branchCubicRelation s))

private theorem eval_cubicRelation {S : Type*} [CommRing S] [Algebra R S]
    (s : Fin 4 → R) (t : Fin 3 → S) (i : Fin 3) :
    MvPolynomial.aeval t (branchCubicRelation s i) =
      t i ^ 3 * algebraMap R S (s 3) - algebraMap R S (s i.castSucc) := by
  simp [branchCubicRelation]

/-- The image of the corresponding polynomial variable. -/
noncomputable def branchQuotientRoot (s : Fin 4 → R) (i : Fin 3) : BranchCubicQuotient s :=
  Ideal.Quotient.mkₐ R _ (MvPolynomial.X i)

theorem branchQuotientRoot_cube_mul (s : Fin 4 → R) (i : Fin 3) :
    branchQuotientRoot s i ^ 3 * algebraMap R (BranchCubicQuotient s) (s 3) =
      algebraMap R (BranchCubicQuotient s) (s i.castSucc) := by
  let q : MvPolynomial (Fin 3) R →ₐ[R] BranchCubicQuotient s := Ideal.Quotient.mkₐ R _
  have hz : q (branchCubicRelation s i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  apply sub_eq_zero.mp
  change q (MvPolynomial.X i) ^ 3 * algebraMap R _ (s 3) - algebraMap R _ (s i.castSucc) = 0
  have hq : q = MvPolynomial.aeval (fun i => q (MvPolynomial.X i)) :=
    MvPolynomial.aeval_unique q
  rw [hq, eval_cubicRelation] at hz
  exact hz

/-- Evaluation sends each normalized local radical to the corresponding chosen root. -/
theorem evaluateBranchRadicals_radical {S : Type*} [CommRing S] [Algebra R S]
    (s : Fin 4 → R) (u : Rˣ) (hu : s 3 = (u : R)) (t : Fin 3 → S)
    (ht : ∀ i, t i ^ 3 * algebraMap R S (s 3) = algebraMap R S (s i.castSucc)) (i : Fin 3) :
    evaluateBranchRadicals s t ht (branchRadical s u i) = t i := by
  have hDegree : characterDegree (branchCoordinateCharacter i) = 1 := by
    fin_cases i <;> decide
  have hProd : (∏ j, t j ^ (branchCoordinateCharacter i j).val) = t i := by
    rw [Finset.prod_eq_single i]
    · have hv : (1 : ZMod 3).val = 1 := by decide
      simp [branchCoordinateCharacter, hv]
    · intro j _ hj
      simp [branchCoordinateCharacter, Pi.single_eq_of_ne hj]
    · simp
  have hInv : (↑(u⁻¹) : R) * s 3 = 1 := by
    rw [hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have he :
      evaluateBranchRadicals s t ht (branchRadical s u i) =
        algebraMap R S (↑(u⁻¹) : R) * branchEvaluationMonomial s t (branchCoordinateCharacter i) := by
    simp [branchRadical, branchBasis, evaluateBranchRadicals, Algebra.smul_def]
  rw [he, branchEvaluationMonomial, hDegree, pow_one, hProd,
    ← mul_assoc, ← map_mul, hInv, map_one, one_mul]

/-- If the fourth section is invertible, the carry algebra has the three cubic
equations as a presentation over the base ring. -/
noncomputable def branchCubicQuotientEquiv (s : Fin 4 → R) (u : Rˣ)
    (hu : s 3 = (u : R)) : BranchCubicQuotient s ≃ₐ[R] BranchAlgebra s := by
  let I := Ideal.span (Set.range (branchCubicRelation s))
  let e : MvPolynomial (Fin 3) R →ₐ[R] BranchAlgebra s := MvPolynomial.aeval (branchRadical s u)
  have hI : ∀ p, p ∈ I → e p = 0 := by
    have h : I ≤ RingHom.ker e.toRingHom := Ideal.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      apply RingHom.mem_ker.mpr
      change MvPolynomial.aeval (branchRadical s u) (branchCubicRelation s i) = 0
      rw [eval_cubicRelation]
      exact sub_eq_zero.mpr (branchRadical_cube_mul s u hu i))
    exact fun p hp => RingHom.mem_ker.mp (h hp)
  let f : BranchCubicQuotient s →ₐ[R] BranchAlgebra s := Ideal.Quotient.liftₐ I e hI
  let t := branchQuotientRoot s
  let g := evaluateBranchRadicals s t (branchQuotientRoot_cube_mul s)
  have hf (i : Fin 3) : f (t i) = branchRadical s u i := by
    change ((Ideal.Quotient.liftₐ I e hI).comp (Ideal.Quotient.mkₐ R I)) (MvPolynomial.X i) = _
    exact (AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I e hI) (MvPolynomial.X i)).trans
      (MvPolynomial.aeval_X _ _)
  have hTop : f.range = ⊤ := by
    apply top_unique
    rw [← branchRadicals_adjoin_eq_top s u hu]
    exact Algebra.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact ⟨t i, hf i⟩)
  have hSurj : Function.Surjective f := by
    intro x
    have hx : x ∈ f.range := by rw [hTop]; trivial
    exact hx
  have hComp : g.comp f = AlgHom.id R (BranchCubicQuotient s) := by
    apply Ideal.Quotient.algHom_ext
    ext i
    change g (f (t i)) = t i
    rw [hf]
    exact evaluateBranchRadicals_radical s u hu t (branchQuotientRoot_cube_mul s) i
  have hLeft : Function.LeftInverse g f := fun x => AlgHom.congr_fun hComp x
  exact AlgEquiv.ofBijective f ⟨hLeft.injective, hSurj⟩

end Uniruledness.AbelianCover
