import Uniruledness.AbelianCover.BranchComplexProjectiveCoordinates
import Uniruledness.AbelianCover.ExplicitBranchComplexSolutionEquiv

/-!
# Scheme points represented by the local cubic solutions
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev K := Spec (CommRingCat.of ℂ)

variable {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i)

private abbrev B := BranchCubicQuotient (C.branchSections ∘ C.perm)

private def selectedBaseEvaluation (z : C.complexBaseDomain) :
    letI := C.ground
    C.ring →ₐ[ℂ] ℂ :=
  ((C.complexBaseDomain_iff_existsUnique z.val).mp z.property).choose

private theorem selectedBaseEvaluation_coordinates (z : C.complexBaseDomain) :
    C.complexPolynomialCoordinates (selectedBaseEvaluation C z) = z.val :=
  ((C.complexBaseDomain_iff_existsUnique z.val).mp z.property).choose_spec.1

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A polynomial cubic solution gives a point of the actual quotient
scheme, with its specified base and radical projective coordinates. -/
theorem ExplicitBranchTransverseChart.complexPolynomialSolution_has_cubicSpecPoint
    (q : C.complexPolynomialSolutions) :
    letI := C.ground
    ∃ x : K ⟶ Spec (CommRingCat.of (B C)),
      x ≫ Spec.map (CommRingCat.ofHom (algebraMap C.ring (B C))) ≫ C.chart =
        complexAffinePoint q.val.1 ≫ hBranchPolynomialChart ℂ i ∧
      x ≫ branchCubicToProjective ℂ C.ring C.branchSections C.perm =
        complexProjectiveSchemePoint (Fin 4) (branchComplexProjectiveChart C.perm q.val.2) := by
  letI := C.ground
  let z : C.complexBaseDomain := ⟨q.val.1, q.property.1⟩
  let t := C.branchSections ∘ C.perm
  let h := selectedBaseEvaluation C z
  let g := MvPolynomial.eval₂Hom h.toRingHom q.val.2
  let J := Ideal.span (range (branchCubicRelation t))
  have hEq (j : Fin 4) : h (C.branchSections j) =
      MvPolynomial.aeval q.val.1 (hBranchPolynomialSection ℂ i j) := by
    rw [C.eval_branchSections h j, selectedBaseEvaluation_coordinates]
  have hRel (j : Fin 3) : g (branchCubicRelation t j) = 0 := by
    simp only [branchCubicRelation, g, map_sub, map_mul, map_pow,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
    apply sub_eq_zero.mpr
    change q.val.2 j ^ 3 * h (C.branchSections (C.perm 3)) =
      h (C.branchSections (C.perm j.castSucc))
    rw [hEq, hEq]
    exact (eq_div_iff q.property.2.1).mp (q.property.2.2 j)
  have hJ : J ≤ RingHom.ker g := Ideal.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    exact RingHom.mem_ker.mpr (hRel j))
  let α : B C →+* ℂ := Ideal.Quotient.lift J g (fun _ hp => RingHom.mem_ker.mp (hJ hp))
  have hBase (a : C.ring) : α (algebraMap C.ring (B C) a) = h a := by
    change g (MvPolynomial.C a) = h a
    exact MvPolynomial.eval₂Hom_C _ _ _
  have hRoot (j : Fin 3) : α (branchQuotientRoot t j) = q.val.2 j := by
    change g (MvPolynomial.X j) = q.val.2 j
    exact MvPolynomial.eval₂Hom_X' _ _ _
  have hP : h.comp C.complexPolynomialRestriction = MvPolynomial.aeval q.val.1 := by
    rw [C.eval_polynomialRestriction h, selectedBaseEvaluation_coordinates]
  let x := Spec.map (CommRingCat.ofHom α)
  refine ⟨x, ?_, ?_⟩
  · have hC : α.comp (algebraMap C.ring (B C)) = h.toRingHom := RingHom.ext hBase
    change Spec.map (CommRingCat.ofHom α) ≫ Spec.map (CommRingCat.ofHom (algebraMap C.ring (B C))) ≫
      C.chart = _
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hC, ← C.polyRestriction_comp,
      ← Spec.map_comp_assoc]
    have hMap : C.polyRestriction ≫ CommRingCat.ofHom h.toRingHom =
        CommRingCat.ofHom (MvPolynomial.aeval q.val.1).toRingHom :=
      CommRingCat.hom_ext (congrArg AlgHom.toRingHom hP)
    rw [hMap]
    rfl
  · have hG (a : ℂ) : α (algebraMap C.ring (B C) (algebraMap ℂ C.ring a)) = a := by
      rw [hBase, h.commutes, Algebra.algebraMap_self_apply]
    have hChart := branchCubicToProjective_complexEvaluation C.branchSections C.perm α hG
    rwa [show (fun j => α (branchQuotientRoot t j)) = q.val.2 from funext hRoot] at hChart

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A complex point of the cubic scheme over a ground-field evaluation
has exactly the base and radical coordinates of a polynomial solution. -/
theorem ExplicitBranchTransverseChart.cubicSpecPoint_has_complexPolynomialSolution :
    letI := C.ground
    ∀ (h : C.ring →ₐ[ℂ] ℂ) (x : K ⟶ Spec (CommRingCat.of (B C))),
      x ≫ Spec.map (CommRingCat.ofHom (algebraMap C.ring (B C))) =
        Spec.map (CommRingCat.ofHom h.toRingHom) →
      ∃ q : C.complexPolynomialSolutions,
        q.val.1 = C.complexPolynomialCoordinates h ∧
        x ≫ branchCubicToProjective ℂ C.ring C.branchSections C.perm =
          complexProjectiveSchemePoint (Fin 4) (branchComplexProjectiveChart C.perm q.val.2) := by
  letI := C.ground
  intro h x hx
  let t := C.branchSections ∘ C.perm
  obtain ⟨g, rfl⟩ := Spec.map_surjective x
  let α : B C →+* ℂ := g.hom
  let z := C.complexPolynomialCoordinates h
  let u (j : Fin 3) := α (branchQuotientRoot t j)
  have hBase (a : C.ring) : α (algebraMap C.ring (B C) a) = h a := by
    rw [← Spec.map_comp] at hx
    exact ConcreteCategory.congr_hom (Spec.map_injective hx) a
  have hDen : h (C.branchSections (C.perm 3)) ≠ 0 := by
    rw [C.denominator_eq]
    exact isUnit_iff_ne_zero.mp (C.denominator.isUnit.map h)
  have hD : MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (C.perm 3)) ≠ 0 :=
    (C.eval_branchSections h (C.perm 3)) ▸ hDen
  have hEq (j : Fin 3) : u j ^ 3 =
      MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (C.perm j.castSucc)) /
        MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (C.perm 3)) := by
    have hR := congrArg α (branchQuotientRoot_cube_mul t j)
    simp only [map_mul, map_pow] at hR
    change u j ^ 3 * α (algebraMap C.ring (B C) (C.branchSections (C.perm 3))) =
      α (algebraMap C.ring (B C) (C.branchSections (C.perm j.castSucc))) at hR
    rw [hBase, hBase] at hR
    apply (eq_div_iff hD).mpr
    rw [← C.eval_branchSections h (C.perm 3), ← C.eval_branchSections h (C.perm j.castSucc)]
    exact hR
  let q : C.complexPolynomialSolutions :=
    ⟨(z, u), C.complexPolynomialCoordinates_mem_complexBaseDomain h, hD, hEq⟩
  refine ⟨q, rfl, ?_⟩
  have hG (a : ℂ) : α (algebraMap C.ring (B C) (algebraMap ℂ C.ring a)) = a := by
    rw [hBase, h.commutes, Algebra.algebraMap_self_apply]
  exact branchCubicToProjective_complexEvaluation C.branchSections C.perm α hG

end

end Uniruledness.AbelianCover
