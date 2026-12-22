import Mathlib.LinearAlgebra.Dimension.Domain
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Normality of étale domains over a normal domain
-/

namespace Uniruledness.AbelianCover

open TensorProduct

private theorem smooth_integrallyClosed_of_fractionTensor (R S K : Type*)
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S] [Algebra R S]
    [CommRing K] [Algebra R K] [IsFractionRing R K] [Algebra.Smooth R S]
    [IsFractionRing S (S ⊗[R] K)] : IsIntegrallyClosed S := by
  let T := S ⊗[R] K
  let f := TensorProduct.toIntegralClosure R S K
  let g : S ⊗[R] integralClosure R K →ₐ[S] T := (integralClosure S T).val.comp f
  have hImage (w : S ⊗[R] integralClosure R K) :
      ∃ a : S, algebraMap S T a = g w := by
    induction w with
    | tmul a x =>
      obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff K).mp (inferInstance : IsIntegrallyClosed R) x.property
      refine ⟨r • a, ?_⟩
      have hEval : g (a ⊗ₜ[R] x) = a ⊗ₜ[R] (x : K) := by
        change Algebra.TensorProduct.map (AlgHom.id S S) (integralClosure R K).val
          (a ⊗ₜ[R] x) = _
        rw [Algebra.TensorProduct.map_tmul]
        rfl
      rw [hEval, ← hr, Algebra.TensorProduct.algebraMap_apply]
      change (r • a) ⊗ₜ[R] (1 : K) = a ⊗ₜ[R] algebraMap R K r
      rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
  apply (isIntegrallyClosed_iff T).mpr
  intro x hx
  obtain ⟨w, hw⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth
    (R := R) (S := S) (B := K)).surjective ⟨x, hx⟩
  obtain ⟨a, ha⟩ := hImage w
  exact ⟨a, ha.trans (congrArg Subtype.val hw)⟩

/-- A domain that is étale over a normal domain and contains it is integrally closed.
The generic tensor product is a domain finite over the base fraction field, so is a field. -/
theorem etale_domain_isIntegrallyClosed (R S : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing S] [IsDomain S] [Algebra R S] [Algebra.Etale R S]
    (hInj : Function.Injective (algebraMap R S)) : IsIntegrallyClosed S := by
  let K := FractionRing R
  let T := S ⊗[R] K
  let _ : Algebra K T := Algebra.TensorProduct.rightAlgebra
  let _ : IsScalarTower R K T := Algebra.TensorProduct.right_isScalarTower
  let _ : IsLocalization ((nonZeroDivisors R).map (algebraMap R S)) T :=
    (Algebra.isLocalization_iff_isPushout (nonZeroDivisors R) K).mpr
      (inferInstance : Algebra.IsPushout R S K T)
  let _ : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T
    (map_le_nonZeroDivisors_of_injective _ hInj le_rfl)
  let _ : Module.Finite K (K ⊗[R] S) := Module.Finite.of_quasiFinite
  let e : (K ⊗[R] S) ≃ₐ[K] T :=
    { (Algebra.TensorProduct.comm R K S).toRingEquiv with commutes' := fun _ => rfl }
  let _ : Module.Finite K T := Module.Finite.of_surjective e.toLinearMap e.surjective
  let _ : Field T := fieldOfFiniteDimensional K T
  let _ : IsFractionRing S T :=
    IsFractionRing.of_semifield_isLocalization ((nonZeroDivisors R).map (algebraMap R S)) T
  exact smooth_integrallyClosed_of_fractionTensor R S K

end Uniruledness.AbelianCover
