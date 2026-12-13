import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Specializing the rank of a finite projective summand
-/

namespace Uniruledness.AbelianCover

open LinearMap
open scoped TensorProduct

noncomputable section

section Generic

variable {R F M N : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Module.Free R N] [Module.Finite R N]

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The trace of the projector of a finite free splitting is the
dimension of the summand after extension to the fraction field. -/
theorem trace_projectiveSummand_eq_genericFinrank
    (l : M →ₗ[R] N) (p : N →ₗ[R] M) (hp : p.comp l = LinearMap.id)
    (n : ℕ) (hRank : Module.finrank F (F ⊗[R] M) = n) :
    LinearMap.trace R N (l.comp p) = (n : R) := by
  let l' := l.baseChange F
  let p' := p.baseChange F
  have hSplit : p'.comp l' = LinearMap.id := by
    change (p.baseChange F).comp (l.baseChange F) = _
    rw [← LinearMap.baseChange_comp, hp, LinearMap.baseChange_id]
  have hInv : Function.LeftInverse p' l' := fun x => DFunLike.congr_fun hSplit x
  have hRange : LinearMap.range (l'.comp p') = LinearMap.range l' :=
    LinearMap.range_comp_of_range_eq_top l' (LinearMap.range_eq_top.mpr hInv.surjective)
  have hIdem : IsIdempotentElem (l'.comp p') := by
    change (l'.comp p').comp (l'.comp p') = l'.comp p'
    apply LinearMap.ext
    intro x
    exact congrArg l' (hInv (p' x))
  haveI : Module.Free F (LinearMap.range (l'.comp p')) :=
    Module.Free.of_basis (Module.Basis.ofVectorSpace F (LinearMap.range (l'.comp p')))
  haveI : Module.Free F (LinearMap.ker (l'.comp p')) :=
    Module.Free.of_basis (Module.Basis.ofVectorSpace F (LinearMap.ker (l'.comp p')))
  have hTrace : LinearMap.trace F (F ⊗[R] N) (l'.comp p') =
      (Module.finrank F (LinearMap.range (l'.comp p')) : F) :=
    hIdem.isProj_range.trace
  rw [hRange, ← (LinearEquiv.ofInjective l' hInv.injective).finrank_eq, hRank] at hTrace
  apply IsFractionRing.injective R F
  rw [← LinearMap.trace_baseChange, LinearMap.baseChange_comp, map_natCast]
  exact hTrace

end Generic

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- At each characteristic-zero field specialization, an idempotent
with given trace has image of that dimension. -/
theorem finrank_range_projector_specialization
    (F : Type*) [Field F] [CharZero F] [Algebra R F]
    (e : M →ₗ[R] M) (he : IsIdempotentElem e) (n : ℕ)
    (ht : LinearMap.trace R M e = (n : R)) :
    Module.finrank F (LinearMap.range (e.baseChange F)) = n := by
  have he₀ : e.comp e = e := he
  have h : IsIdempotentElem (e.baseChange F) := by
    change (e.baseChange F).comp (e.baseChange F) = e.baseChange F
    rw [← LinearMap.baseChange_comp, he₀]
  haveI : Module.Free F (LinearMap.range (e.baseChange F)) :=
    Module.Free.of_basis (Module.Basis.ofVectorSpace F (LinearMap.range (e.baseChange F)))
  haveI : Module.Free F (LinearMap.ker (e.baseChange F)) :=
    Module.Free.of_basis (Module.Basis.ofVectorSpace F (LinearMap.ker (e.baseChange F)))
  have hh : LinearMap.trace F (F ⊗[R] M) (e.baseChange F) =
      (Module.finrank F (LinearMap.range (e.baseChange F)) : F) := h.isProj_range.trace
  rw [LinearMap.trace_baseChange, ht, map_natCast] at hh
  exact_mod_cast hh.symm

end

end Uniruledness.AbelianCover
