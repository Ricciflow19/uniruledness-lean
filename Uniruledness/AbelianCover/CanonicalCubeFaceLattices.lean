import Uniruledness.AbelianCover.CanonicalCubeRationalFrames

/-!
# Gluing the cubed canonical rational frame lattices
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

universe u v

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance canonicalCubeFaceLatticeBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev F := (toricScheme K).functionField

variable [CharZero (F K)] {M : Type v} [AddCommGroup M] [Module (F K) M]

set_option maxHeartbeats 4300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The cubed canonical frames from two maximal toric charts generate
the same rational lattice over their common face. -/
theorem canonicalCubeRationalFrame_face_span (s : FanFace) (i j : MaximalChart)
    (hi : s.val ⊆ chartFacets i) (hj : s.val ⊆ chartFacets j) (x : M) :
    let A := ChartRing K s.val
    letI : Module A M := Module.compHom M (branchLogFaceFieldMap K s)
    Submodule.span A ({canonicalCubeRationalFrame K j • x} : Set M) =
      Submodule.span A {canonicalCubeRationalFrame K i • x} := by
  let A := ChartRing K s.val
  letI : Module A M := Module.compHom M (branchLogFaceFieldMap K s)
  let u := divisorTransition K canonicalCubeBaseDivisor hi hj
  let y : M := canonicalCubeRationalFrame K i • x
  have h : canonicalCubeRationalFrame K j • x = (u : A) • y := by
    rw [canonicalCubeRationalFrame_transition K s i j hi hj, mul_smul]
    rfl
  change Submodule.span A ({canonicalCubeRationalFrame K j • x} : Set M) = Submodule.span A {y}
  rw [h]
  exact Submodule.span_singleton_smul_eq u.isUnit y

end

end Uniruledness.AbelianCover
