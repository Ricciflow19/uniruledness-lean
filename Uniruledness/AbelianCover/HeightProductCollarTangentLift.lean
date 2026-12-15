import Uniruledness.AbelianCover.MorseBandFromBordism
import Uniruledness.AbelianCover.OpenProductLineSlice

/-! The product identification of a height collar carries the
stabilized tangent bundle of its slice into the ambient tangent bundle. -/

namespace Uniruledness.AbelianCover

open Bundle Function TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

variable {E F H K W P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace W] [TopologicalSpace P]
  [ChartedSpace H W] [ChartedSpace K P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [IsManifold I ∞ W] [IsManifold J ∞ P]
  {height : W → ℝ} {a : ℝ}

/-- A height collar defines a slice of an open product chart. -/
def HeightProductCollar.toOpenProductLineSlice (C : HeightProductCollar I J (P := P) height a) :
    OpenProductLineSlice I J 𝓘(ℝ, ℝ) W P C.interval where
  region := C.region
  point := ⟨a, C.level_mem⟩
  identify := C.identify
  line := ContinuousLinearEquiv.refl ℝ ℝ

/-- Include the slice of the product collar at its marked height. -/
def HeightProductCollar.levelInclusion (C : HeightProductCollar I J (P := P) height a) : C(P, W) :=
  C.toOpenProductLineSlice.inclusion

/-- The differential of the product collar is an isomorphism from
the tangent space of the slice plus its collar line. -/
def HeightProductCollar.levelTangentLift (C : HeightProductCollar I J (P := P) height a) (p : P) :
    (F × ℝ) ≃L[ℝ] E :=
  C.toOpenProductLineSlice.tangentLift p

/-- The collar differential transports continuous tangent vectors
along a parametrized slice to continuous ambient tangent vectors. -/
theorem HeightProductCollar.continuous_levelTangentLift
    (C : HeightProductCollar I J (P := P) height a)
    {Y : Type*} [TopologicalSpace Y] (f : Y → P) (v : ∀ y, TangentSpace J (f y))
    (hv : Continuous (fun y => TotalSpace.mk' F (f y) (v y)))
    (r : Y → ℝ) (hr : Continuous r) :
    Continuous (fun y => (TotalSpace.mk' E (C.levelInclusion (f y))
      (C.levelTangentLift (f y) (v y, r y)) : TangentBundle I W)) := by
  exact C.toOpenProductLineSlice.continuous_tangentLift f v hv r hr

end

end Uniruledness.AbelianCover
