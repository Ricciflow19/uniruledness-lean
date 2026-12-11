import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Differential of eventually equal maps to a model vector space
-/

namespace Uniruledness.AbelianCover

open Bundle Filter
open scoped Manifold Topology

variable {𝕜 E H N V : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  [TopologicalSpace N] [ChartedSpace H N] {I : ModelWithCorners 𝕜 E H}
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Identify the target tangent fibers with the vector model to compare
the differentials of two coordinate maps agreeing near the point. -/
theorem mfderiv_toModel_eq_of_eventuallyEq {q : N} {f g : N → V} (h : f =ᶠ[𝓝 q] g) :
    (mfderiv I (𝓘(𝕜, V)) f q : E →L[𝕜] V) = mfderiv I (𝓘(𝕜, V)) g q := by
  have hEq := h.mfderiv_eq (I := I) (I' := 𝓘(𝕜, V))
  have hAt : f q = g q := h.eq_of_nhds
  have hCast (a b : V) (hab : a = b) :
      (tangentSpaceCast (𝓘(𝕜, V)) a b).toContinuousLinearMap = ContinuousLinearMap.id 𝕜 V := by
    subst b
    rfl
  change (mfderiv I (𝓘(𝕜, V)) f q : E →L[𝕜] V) =
    (tangentSpaceCast (𝓘(𝕜, V)) (g q) (f q)).toContinuousLinearMap.comp
      (mfderiv I (𝓘(𝕜, V)) g q) at hEq
  rw [hCast _ _ hAt.symm] at hEq
  exact hEq.trans (ContinuousLinearMap.ext fun _ => rfl)

end Uniruledness.AbelianCover
