import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.LocalProperties.FinitePresentation
import Mathlib.RingTheory.PicardGroup

/-!
# The evaluation pairing after flat base change

For a finitely presented module, the dual commutes with flat base
change. The resulting equivalence carries evaluation to evaluation.
-/

namespace Uniruledness.AppendixA

open TensorProduct TensorProduct.AlgebraTensorModule

variable (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
variable [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]

/-- Base change of the dual of a finitely presented module along a flat algebra. -/
noncomputable def finitePresentationBaseChangeDual :
    S ⊗[R] Module.Dual R M ≃ₗ[S] Module.Dual S (S ⊗[R] M) :=
  (Module.FinitePresentation.isBaseChange_map (R := R) (M := M) (N := R) S).equiv ≪≫ₗ
    (AlgebraTensorModule.rid R S S).congrRight

theorem finitePresentationBaseChangeDual_tmul (a : S) (φ : Module.Dual R M) :
    finitePresentationBaseChangeDual R S M (a ⊗ₜ[R] φ) = a • φ.baseChange S := by
  simp [finitePresentationBaseChangeDual, IsBaseChange.equiv_tmul, Module.Dual.baseChange,
    LinearEquiv.congrRight]
  rfl

private noncomputable def distributeEvaluation :
    S ⊗[R] (Module.Dual R M ⊗[R] M) ≃ₗ[S] Module.Dual S (S ⊗[R] M) ⊗[S] (S ⊗[R] M) :=
  distribBaseChange R S (Module.Dual R M) M ≪≫ₗ
    TensorProduct.congr (finitePresentationBaseChangeDual R S M) (LinearEquiv.refl S (S ⊗[R] M))

/-- Compatibility of the contraction map with flat base change. -/
theorem baseChange_contraction :
    (AlgebraTensorModule.rid R S S).toLinearMap ∘ₗ (contractLeft R M).baseChange S =
      contractLeft S (S ⊗[R] M) ∘ₗ (distributeEvaluation R S M).toLinearMap := by
  ext a φ
  simp [distributeEvaluation, finitePresentationBaseChangeDual_tmul, Algebra.smul_def, mul_comm]

theorem baseChange_contraction_bijective [Module.Invertible S (S ⊗[R] M)] :
    Function.Bijective ((contractLeft R M).baseChange S) := by
  have h : Function.Bijective ((AlgebraTensorModule.rid R S S).toLinearMap ∘ₗ
      (contractLeft R M).baseChange S) := by
    rw [baseChange_contraction]
    exact (Module.Invertible.bijective (R := S) (M := S ⊗[R] M)).comp
      (distributeEvaluation R S M).bijective
  refine ⟨Function.Injective.of_comp h.1, ?_⟩
  intro x
  obtain ⟨y, hy⟩ := h.2 ((AlgebraTensorModule.rid R S S) x)
  exact ⟨y, (AlgebraTensorModule.rid R S S).injective hy⟩

omit [Module.FinitePresentation R M] in
/-- Invertibility of a module can be checked on principal opens. -/
theorem invertible_of_principalCover (s : Set R) (hs : Ideal.span s = ⊤)
    (h : ∀ r : s, Module.Invertible (Localization.Away r.val) (LocalizedModule.Away r.val M)) :
    Module.Invertible R M := by
  let _ : Module.FinitePresentation R M := Module.FinitePresentation.of_localizationSpan s hs fun r => by
    let _ := h r
    exact Module.finitePresentation_of_projective _ _
  constructor
  let f (r : s) := TensorProduct.mk R (Localization.Away r.val) (Module.Dual R M ⊗[R] M) 1
  let g (r : s) := TensorProduct.mk R (Localization.Away r.val) R 1
  let _ (r : s) : IsLocalizedModule.Away r.val (f r) :=
    (isLocalizedModule_iff_isBaseChange _ _ _).mpr (TensorProduct.isBaseChange R _ _)
  let _ (r : s) : IsLocalizedModule.Away r.val (g r) :=
    (isLocalizedModule_iff_isBaseChange _ _ _).mpr (TensorProduct.isBaseChange R _ _)
  apply bijective_of_isLocalized_span s hs _ f _ g
  intro r
  let A := Localization.Away r.val
  let p := contractLeft R M
  have hc : IsLocalizedModule.map (Submonoid.powers r.val) (f r) (g r) p =
      (p.baseChange A).restrictScalars R := by
    apply IsLocalizedModule.linearMap_ext (Submonoid.powers r.val) (f r) (g r)
    apply LinearMap.ext
    intro x
    exact IsLocalizedModule.map_apply (Submonoid.powers r.val) (f r) (g r) p x
  rw [hc]
  let _ := h r
  let _ : Module.Invertible A (A ⊗[R] M) :=
    Module.Invertible.congr (LocalizedModule.isBaseChange (Submonoid.powers r.val) M).equiv.symm
  let _ : Module.Flat R A := IsLocalization.flat A (Submonoid.powers r.val)
  exact baseChange_contraction_bijective R A M

end Uniruledness.AppendixA
