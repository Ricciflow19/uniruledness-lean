import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.Height
import Uniruledness.AbelianCover.TorsionModuleFiniteLength

/-!
# Localized composition lengths at prime ideals
-/

namespace Uniruledness.AbelianCover

open scoped TensorProduct

noncomputable section

universe u v

variable {R : Type u} [CommRing R]

/-- The length over the local ring of the base change of a module
to the corresponding prime localization. -/
def localizedModuleLength (p : PrimeSpectrum R) (M : Type v) [AddCommGroup M] [Module R M] : ℕ∞ :=
  Module.length (Localization.AtPrime p.asIdeal) ((Localization.AtPrime p.asIdeal) ⊗[R] M)

variable {M N P : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- Localized composition length is additive in short exact sequences,
since localization is flat. -/
theorem localizedModuleLength_eq_add_of_exact (p : PrimeSpectrum R)
    (f : N →ₗ[R] M) (g : M →ₗ[R] P)
    (hf : Function.Injective f) (hg : Function.Surjective g) (he : Function.Exact f g) :
    localizedModuleLength p M = localizedModuleLength p N + localizedModuleLength p P := by
  let A := Localization.AtPrime p.asIdeal
  letI : Module.Flat R A := Localization.flat R p.asIdeal.primeCompl
  have hf' : Function.Injective (LinearMap.baseChange A f) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap f hf
  have he' : Function.Exact (LinearMap.baseChange A f) (LinearMap.baseChange A g) := by
    rw [LinearMap.baseChange_eq_lTensor,LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_exact A he
  exact Module.length_eq_add_of_exact _ _ hf' (LinearMap.baseChange_surjective A hg) he'

/-- Localized length is invariant under an isomorphism of the
original modules. -/
theorem localizedModuleLength_linearEquiv (p : PrimeSpectrum R) (e : M ≃ₗ[R] N) :
    localizedModuleLength p M = localizedModuleLength p N := by
  let A := Localization.AtPrime p.asIdeal
  letI : Module.Flat R A := Localization.flat R p.asIdeal.primeCompl
  let f := LinearMap.baseChange A e.toLinearMap
  have hf : Function.Injective f := by
    change Function.Injective (LinearMap.baseChange A e.toLinearMap)
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ e.injective
  have hs : Function.Surjective f := LinearMap.baseChange_surjective A e.surjective
  exact (LinearEquiv.ofBijective f ⟨hf,hs⟩).length_eq

/-- A prime-quotient module localizes to the quotient by the
extended prime ideal. -/
def localizedQuotientEquiv (p : PrimeSpectrum R) (q : Ideal R) :
    ((Localization.AtPrime p.asIdeal) ⊗[R] (R ⧸ q)) ≃ₗ[Localization.AtPrime p.asIdeal]
      (Localization.AtPrime p.asIdeal ⧸ q.map (algebraMap R (Localization.AtPrime p.asIdeal))) := by
  let A := Localization.AtPrime p.asIdeal
  let E := Algebra.TensorProduct.tensorQuotientEquiv (R := R) A R A q
  let T := A ⊗[R] R
  let I := q.map (Algebra.TensorProduct.includeRight : R →ₐ[R] T).toRingHom
  let e := Algebra.TensorProduct.rid R A A
  have hMap : q.map (algebraMap R A) = I.map e.toRingHom := by
    rw [Ideal.map_map]
    have he : e.toRingHom.comp (Algebra.TensorProduct.includeRight : R →ₐ[R] T).toRingHom =
        algebraMap R A := by
      ext r
      change e ((1 : A) ⊗ₜ[R] r) = algebraMap R A r
      rw [Algebra.TensorProduct.rid_tmul,Algebra.smul_def,mul_one]
    rw [he]
  let G := Ideal.quotientEquivAlg I (q.map (algebraMap R A)) e hMap
  exact (E.trans G).toLinearEquiv

/-- A prime quotient has length one at its own prime localization. -/
theorem localizedModuleLength_primeQuotient_same (p : PrimeSpectrum R) :
    localizedModuleLength p (R ⧸ p.asIdeal) = 1 := by
  let A := Localization.AtPrime p.asIdeal
  let I := p.asIdeal.map (algebraMap R A)
  have hI : I = IsLocalRing.maximalIdeal A :=
    IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal A
  have h := (localizedQuotientEquiv p p.asIdeal).length_eq
  change localizedModuleLength p (R ⧸ p.asIdeal) = Module.length A (A ⧸ I) at h
  rw [h,hI]
  letI := Ideal.Quotient.field (IsLocalRing.maximalIdeal A)
  rw [Module.length_eq_of_surjective (R := A ⧸ IsLocalRing.maximalIdeal A)
    (S := A) Ideal.Quotient.mk_surjective]
  exact Module.length_eq_one _ _

/-- The quotient by a prime that is not below the localization prime
has length zero at that localization. -/
theorem localizedModuleLength_primeQuotient_of_not_le (p : PrimeSpectrum R) (q : Ideal R)
    (hq : ¬q ≤ p.asIdeal) :
    localizedModuleLength p (R ⧸ q) = 0 := by
  let A := Localization.AtPrime p.asIdeal
  let I := q.map (algebraMap R A)
  have hI : I = ⊤ := IsLocalization.AtPrime.map_eq_top_of_not_le A hq
  have h := (localizedQuotientEquiv p q).length_eq
  change localizedModuleLength p (R ⧸ q) = Module.length A (A ⧸ I) at h
  rw [h,hI]
  exact Module.length_eq_zero

variable [IsDomain R] [IsNoetherianRing R] [Module.Finite R M]

/-- For a finite module annihilated by a nonzero scalar, each
height-one localization has finite length. -/
theorem localizedModuleLength_ne_top_of_annihilated
    (p : PrimeSpectrum R) (hp : p.asIdeal.height = 1)
    (b : R) (hb : b ≠ 0) (hKill : ∀ x : M, b • x = 0) :
    localizedModuleLength p M ≠ ⊤ := by
  let A := Localization.AtPrime p.asIdeal
  letI : IsDomain A := inferInstanceAs (IsDomain (Localization.AtPrime p.asIdeal))
  letI : IsNoetherianRing A := inferInstanceAs (IsNoetherianRing (Localization.AtPrime p.asIdeal))
  letI : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr (by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal A,hp]
    exact le_rfl)
  letI : Module.Finite A (A ⊗[R] M) := Module.Finite.base_change R A M
  have hNonzero : algebraMap R A b ≠ 0 :=
    fun h => hb (IsLocalization.injective (M := p.asIdeal.primeCompl) A (by
      intro r hr
      change r ∉ p.asIdeal at hr
      exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun he => hr (he.symm ▸ p.asIdeal.zero_mem)))
      (h.trans (map_zero _).symm))
  have hAnn (x : A ⊗[R] M) : algebraMap R A b • x = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
        change (algebraMap R A b) • (x ⊗ₜ[R] y) = 0
        calc
          (algebraMap R A b) • (x ⊗ₜ[R] y) = b • (x ⊗ₜ[R] y) :=
            IsScalarTower.algebraMap_smul A b _
          _ = x ⊗ₜ[R] (b • y) := (TensorProduct.tmul_smul (R := R) b x y).symm
          _ = 0 := by rw [hKill,TensorProduct.tmul_zero]
    | add x y hx hy => rw [smul_add,hx,hy,add_zero]
  exact finiteModule_length_ne_top_of_annihilated (algebraMap R A b) hNonzero hAnn

end

end Uniruledness.AbelianCover
