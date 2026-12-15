import Uniruledness.AbelianCover.MorseBandFromBordism
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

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

/-- Include the slice of the product collar at its marked height. -/
def HeightProductCollar.levelInclusion (C : HeightProductCollar I J (P := P) height a) : C(P, W) :=
  ⟨fun p => (C.identify (p, ⟨a, C.level_mem⟩)).val,
    continuous_subtype_val.comp (C.identify.continuous.comp (continuous_id.prodMk continuous_const))⟩

/-- The differential of the product collar is an isomorphism from
the tangent space of the slice plus its collar line. -/
def HeightProductCollar.levelTangentLift (C : HeightProductCollar I J (P := P) height a) (p : P) :
    (F × ℝ) ≃L[ℝ] E :=
  (isLocalDiffeomorph_inclusion_comp_diffeomorph C.region C.identify).mfderivToContinuousLinearEquiv
    (by simp) (p, ⟨a, C.level_mem⟩)

/-- The collar differential transports continuous tangent vectors
along a parametrized slice to continuous ambient tangent vectors. -/
theorem HeightProductCollar.continuous_levelTangentLift
    (C : HeightProductCollar I J (P := P) height a)
    {Y : Type*} [TopologicalSpace Y] (f : Y → P) (v : ∀ y, TangentSpace J (f y))
    (hv : Continuous (fun y => TotalSpace.mk' F (f y) (v y)))
    (r : Y → ℝ) (hr : Continuous r) :
    Continuous (fun y => (TotalSpace.mk' E (C.levelInclusion (f y))
      (C.levelTangentLift (f y) (v y, r y)) : TangentBundle I W)) := by
  let b : C.interval := ⟨a, C.level_mem⟩
  let G : P × C.interval → W := Subtype.val ∘ C.identify
  have hG : ContMDiff (J.prod 𝓘(ℝ, ℝ)) I ∞ G := contMDiff_subtype_val.comp C.identify.contMDiff
  have hT := hG.continuous_tangentMap (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hRight : Continuous (fun y => (TotalSpace.mk' ℝ b (r y) : TangentBundle 𝓘(ℝ, ℝ) C.interval)) :=
    (FiberBundle.totalSpaceMk_isInducing ℝ (TangentSpace (M := C.interval) 𝓘(ℝ, ℝ)) b).continuous.comp hr
  have hProd : Continuous (fun y =>
      (TotalSpace.mk' (F × ℝ) (f y, b) (v y, r y) : TangentBundle (J.prod 𝓘(ℝ, ℝ)) (P × C.interval))) :=
    (contMDiff_equivTangentBundleProd_symm (I := J) (I' := 𝓘(ℝ, ℝ)) (n := ∞)).continuous.comp
      (hv.prodMk hRight)
  exact hT.comp hProd

end

end Uniruledness.AbelianCover
