import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Specialization in finite free coordinates
-/

namespace Uniruledness.AbelianCover

open LinearMap
open scoped Matrix

noncomputable section

variable {R F ι : Type*} [CommRing R] [Field F] [Fintype ι] [DecidableEq ι]

/-- Evaluate the entries of an endomorphism of a finite coordinate
module at a field-valued point. -/
def specializeFreeEnd (ε : R →+* F) (e : (ι → R) →ₗ[R] (ι → R)) :
    (ι → F) →ₗ[F] (ι → F) :=
  Matrix.toLin' ((LinearMap.toMatrix' e).map ε)

theorem specializeFreeEnd_apply (ε : R →+* F) (e : (ι → R) →ₗ[R] (ι → R))
    (v : ι → F) (i : ι) :
    specializeFreeEnd ε e v i = ∑ j, ε (e (Pi.single j 1) i) * v j := by
  simp only [specializeFreeEnd, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, LinearMap.toMatrix'_apply]

theorem specializeFreeEnd_eval (ε : R →+* F) (e : (ι → R) →ₗ[R] (ι → R)) (v : ι → R) :
    specializeFreeEnd ε e (fun i => ε (v i)) = fun i => ε (e v i) := by
  funext i
  change (((LinearMap.toMatrix' e).map ε) *ᵥ (ε ∘ v)) i = _
  rw [← RingHom.map_mulVec, LinearMap.toMatrix'_mulVec]

theorem specializeFreeEnd_comp (ε : R →+* F) (e f : (ι → R) →ₗ[R] (ι → R)) :
    specializeFreeEnd ε (e.comp f) = (specializeFreeEnd ε e).comp (specializeFreeEnd ε f) := by
  change Matrix.toLin' ((LinearMap.toMatrix' (e * f)).map ε) = _
  rw [LinearMap.toMatrix'_mul]
  change Matrix.toLin' (ε.mapMatrix (LinearMap.toMatrix' e * LinearMap.toMatrix' f)) = _
  rw [map_mul, Matrix.toLin'_mul]
  rfl

theorem specializeFreeEnd_trace (ε : R →+* F) (e : (ι → R) →ₗ[R] (ι → R)) :
    LinearMap.trace F (ι → F) (specializeFreeEnd ε e) =
      ε (LinearMap.trace R (ι → R) e) := by
  rw [LinearMap.trace_eq_matrix_trace F (Pi.basisFun F ι),
    LinearMap.trace_eq_matrix_trace R (Pi.basisFun R ι)]
  change Matrix.trace (LinearMap.toMatrix' (specializeFreeEnd ε e)) =
    ε (Matrix.trace (LinearMap.toMatrix' e))
  rw [specializeFreeEnd, LinearMap.toMatrix'_toLin']
  exact (AddMonoidHom.map_trace ε.toAddMonoidHom _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Specializing the projector preserves the rank given by its trace. -/
theorem specializeFreeEnd_range_finrank [CharZero F]
    (ε : R →+* F) (e : (ι → R) →ₗ[R] (ι → R)) (he : e.comp e = e)
    (n : ℕ) (ht : LinearMap.trace R (ι → R) e = (n : R)) :
    Module.finrank F (LinearMap.range (specializeFreeEnd ε e)) = n := by
  let g := specializeFreeEnd ε e
  have hg : IsIdempotentElem g := by
    change g.comp g = g
    rw [← specializeFreeEnd_comp ε e e, he]
  have htr : LinearMap.trace F (ι → F) g =
      (Module.finrank F (LinearMap.range g) : F) := hg.isProj_range.trace
  rw [specializeFreeEnd_trace, ht, map_natCast] at htr
  exact_mod_cast htr.symm

end

end Uniruledness.AbelianCover
