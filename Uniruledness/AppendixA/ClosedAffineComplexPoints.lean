import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The complex points of a closed affine subscheme form a closed analytic subset
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Set

noncomputable section

variable {I : Type}

private abbrev A := MvPolynomial I ℂ
private abbrev S := Spec (CommRingCat.of (A (I := I)))
private abbrev C := Spec (CommRingCat.of ℂ)

/-- The scheme point obtained by evaluating the coordinate variables. -/
def complexAffinePoint (z : I → ℂ) : C ⟶ S (I := I) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ) z).toRingHom)

theorem complexPolynomialEvaluation_continuous (g : A (I := I)) :
    Continuous (fun z : I → ℂ => MvPolynomial.aeval z g) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.aeval_C, Algebra.algebraMap_self_apply] using
      (continuous_const : Continuous (fun _ : I → ℂ => a))
  | add g h hg hh =>
    have e : (fun z : I → ℂ => MvPolynomial.aeval z (g + h)) =
        (fun z : I → ℂ => MvPolynomial.aeval z g) +
          (fun z : I → ℂ => MvPolynomial.aeval z h) := by
      funext z
      exact map_add (MvPolynomial.aeval z) g h
    rw [e]
    exact hg.add hh
  | mul_X g i hg =>
    have e : (fun z : I → ℂ => MvPolynomial.aeval z (g * MvPolynomial.X i)) =
        (fun z : I → ℂ => MvPolynomial.aeval z g) * (fun z : I → ℂ => z i) := by
      funext z
      simp only [map_mul, MvPolynomial.aeval_X, Pi.mul_apply]
    rw [e]
    exact hg.mul (continuous_apply i)

private def affineComplexZeroSet (J : Ideal (A (I := I))) : Set (I → ℂ) :=
  {z | ∀ g ∈ J, MvPolynomial.aeval z g = 0}

private theorem affineComplexZeroSet_isClosed (J : Ideal (A (I := I))) :
    IsClosed (affineComplexZeroSet J) := by
  have h : affineComplexZeroSet J =
      ⋂ g : J, (fun z : I → ℂ => MvPolynomial.aeval z (g : A (I := I))) ⁻¹' {0} := by
    ext z
    simp only [affineComplexZeroSet, mem_setOf_eq, mem_iInter, mem_preimage, mem_singleton_iff,
      Subtype.forall]
  rw [h]
  exact isClosed_iInter (fun g => isClosed_singleton.preimage (complexPolynomialEvaluation_continuous g.val))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- In ordinary complex affine coordinates, the field points that
factor through any closed subscheme form a closed set. -/
theorem complexAffinePoints_closedImmersion_isClosed {X : Scheme} (f : X ⟶ S (I := I))
    [IsClosedImmersion f] :
    IsClosed {z : I → ℂ | ∃ x : C ⟶ X, x ≫ f = complexAffinePoint z} := by
  obtain ⟨J, e, he⟩ := IsClosedImmersion.Spec_iff.mp (inferInstance : IsClosedImmersion f)
  have hSet : {z : I → ℂ | ∃ x : C ⟶ X, x ≫ f = complexAffinePoint z} = affineComplexZeroSet J := by
    ext z
    let q := CommRingCat.ofHom (Ideal.Quotient.mk J)
    let a := CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ) z).toRingHom
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨g, hg⟩ := Spec.map_surjective (x ≫ e.hom)
      have h : q ≫ g = a := by
        apply Spec.map_injective
        rw [Spec.map_comp, hg, Category.assoc, ← he]
        exact hx
      intro t ht
      have hAt := ConcreteCategory.congr_hom h t
      change g (Ideal.Quotient.mk J t) = MvPolynomial.aeval z t at hAt
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ht, map_zero] at hAt
      exact hAt.symm
    · intro hz
      let g := Ideal.Quotient.lift J a.hom hz
      refine ⟨Spec.map (CommRingCat.ofHom g) ≫ e.inv, ?_⟩
      rw [Category.assoc, he, e.inv_hom_id_assoc, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro t
      rfl
  rw [hSet]
  exact affineComplexZeroSet_isClosed J

end

end Uniruledness.AppendixA
