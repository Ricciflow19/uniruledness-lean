import Uniruledness.AppendixA.AffineExtensionFieldPoints
import Uniruledness.AppendixA.ClosedAffineComplexPoints

/-!
# Complex embeddings induced by closed immersions of affine spaces
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Topology

noncomputable section

variable {I J : Type}

private abbrev A (I : Type) := MvPolynomial I ℂ
private abbrev S (I : Type) := Spec (CommRingCat.of (A I))
private abbrev base (I : Type) := Spec.map (CommRingCat.ofHom (algebraMap ℂ (A I)))

set_option backward.isDefEq.respectTransparency false in
/-- Every complex point of a polynomial affine space is evaluation
at the values of its variables. -/
theorem exists_complexAffinePoint_eq (x : Spec (CommRingCat.of ℂ) ⟶ S I)
    (hx : x ≫ base I = 𝟙 _) :
    ∃ z : I → ℂ, complexAffinePoint z = x := by
  let E := affineExtensionFieldPointEquiv ℂ ℂ (A I)
  have hBase : x ≫ base I = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) := by
    simpa using hx
  let a := E ⟨x, hBase⟩
  let z (i : I) := a (MvPolynomial.X i)
  have hEval : MvPolynomial.aeval z = a := by
    apply MvPolynomial.algHom_ext
    intro i
    exact MvPolynomial.aeval_X z i
  refine ⟨z, ?_⟩
  unfold complexAffinePoint
  rw [hEval, ← affineExtensionFieldPointEquiv_symm_val ℂ ℂ (A I) a]
  exact congrArg Subtype.val (E.symm_apply_apply ⟨x, hBase⟩)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A closed immersion of complex polynomial affine spaces induces
an embedding of their complex coordinate spaces. Its inverse on the
image is given by polynomial functions. -/
theorem closedImmersion_affinePolynomialComplex_embedding_with_inverse (f : S I ⟶ S J) [IsClosedImmersion f]
    (hf : f ≫ base J = base I) :
    ∃ (P : J → A I) (Q : I → A J),
      let e (z : I → ℂ) (j : J) := MvPolynomial.aeval z (P j)
      let t (z : J → ℂ) (i : I) := MvPolynomial.aeval z (Q i)
      IsEmbedding e ∧ Function.LeftInverse t e ∧
        ∀ z, complexAffinePoint z ≫ f = complexAffinePoint (e z) := by
  let q := Spec.preimage f
  have hq : Spec.map q = f := Spec.map_preimage f
  let F : A J →ₐ[ℂ] A I := by
    refine ⟨q.hom, ?_⟩
    intro c
    have h := congrArg Spec.preimage hf
    rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map] at h
    exact ConcreteCategory.congr_hom h c
  have hSurj : Function.Surjective F := by
    let a := Scheme.ΓSpecIso (CommRingCat.of (A J))
    let b := Scheme.ΓSpecIso (CommRingCat.of (A I))
    have hNat : a.inv ≫ f.appTop = q ≫ b.inv := by
      rw [← hq]
      exact (Scheme.ΓSpecIso_inv_naturality q).symm
    have hTop := (IsClosedImmersion.isAffine_surjective_of_isAffine f).2
    intro y
    obtain ⟨t, ht⟩ := hTop (b.inv y)
    refine ⟨a.hom t, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso b.inv).1
    have hAt := ConcreteCategory.congr_hom hNat (a.hom t)
    change f.appTop (a.inv (a.hom t)) = b.inv (q (a.hom t)) at hAt
    have hInv : a.inv (a.hom t) = t := by
      exact ConcreteCategory.congr_hom a.hom_inv_id t
    exact (hAt.symm.trans (congrArg f.appTop hInv)).trans ht
  let e (z : I → ℂ) (j : J) := MvPolynomial.aeval z (F (MvPolynomial.X j))
  have he : Continuous e :=
    continuous_pi (fun j => complexPolynomialEvaluation_continuous (F (MvPolynomial.X j)))
  have hEval (z : I → ℂ) : MvPolynomial.aeval (e z) = (MvPolynomial.aeval z).comp F := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [MvPolynomial.aeval_X, AlgHom.comp_apply]
  choose B hB using fun i : I => hSurj (MvPolynomial.X i)
  let t (z : J → ℂ) (i : I) := MvPolynomial.aeval z (B i)
  have ht : Continuous t := continuous_pi (fun i => complexPolynomialEvaluation_continuous (B i))
  have hInv : Function.LeftInverse t e := by
    intro z
    funext i
    change MvPolynomial.aeval (e z) (B i) = z i
    rw [hEval, AlgHom.comp_apply, hB, MvPolynomial.aeval_X]
  refine ⟨fun j => F (MvPolynomial.X j), B, hInv.isEmbedding ht he, hInv, fun z => ?_⟩
  unfold complexAffinePoint
  rw [← hq, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom (hEval z).symm

/-- The closed immersion induces the indicated complex polynomial embedding. -/
theorem closedImmersion_affinePolynomialComplex_embedding (f : S I ⟶ S J) [IsClosedImmersion f]
    (hf : f ≫ base J = base I) :
    ∃ e : (I → ℂ) → (J → ℂ), IsEmbedding e ∧
      ∀ z, complexAffinePoint z ≫ f = complexAffinePoint (e z) := by
  obtain ⟨P, _, he, _, hPoint⟩ := closedImmersion_affinePolynomialComplex_embedding_with_inverse f hf
  exact ⟨fun z j => MvPolynomial.aeval z (P j), he, hPoint⟩

end

end Uniruledness.AppendixA
