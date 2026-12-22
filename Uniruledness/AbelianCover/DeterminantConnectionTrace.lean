import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Derivation.Basic

/-!
# The trace of curvature in a local connection frame
-/

namespace Uniruledness.AbelianCover

variable {K R n : Type*} [CommRing K] [CommRing R] [Algebra K R] [Fintype n]

private theorem trace_map_derivation (d : Derivation K R R) (A : Matrix n n R) :
    (A.map d).trace = d A.trace := by
  change (∑ i, d (A i i)) = d (∑ i, A i i)
  exact (map_sum d _ _).symm

/-- The trace of the connection curvature matrix equals the curvature of
the traced connection form. The two matrix products contribute the
trace of a commutator, which vanishes. -/
theorem determinantConnection_curvatureTrace
    (d e : Derivation K R R) (A_d A_e A_bracket : Matrix n n R) :
    ((A_e.map d - A_d.map e) + (A_d * A_e - A_e * A_d) - A_bracket).trace =
      d A_e.trace - e A_d.trace - A_bracket.trace := by
  rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    trace_map_derivation, trace_map_derivation, Matrix.trace_mul_comm A_d A_e, sub_self, add_zero]

end Uniruledness.AbelianCover
