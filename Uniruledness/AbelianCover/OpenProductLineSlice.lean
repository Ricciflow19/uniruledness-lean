import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real

/-! A slice of an open product chart has its tangent bundle plus one
line canonically identified with the restriction of the ambient tangent
bundle once the line coordinate is chosen. This applies at endpoints
of a product chart modeled on a half-line. -/

namespace Uniruledness.AbelianCover

open Bundle Function TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

variable {E F G H K L W P T : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace L]
  [TopologicalSpace W] [TopologicalSpace P] [TopologicalSpace T]
  [ChartedSpace H W] [ChartedSpace K P] [ChartedSpace L T]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {D : ModelWithCorners ℝ G L}
  [IsManifold I ∞ W] [IsManifold J ∞ P] [IsManifold D ∞ T]

/-- A selected slice in an open product chart with one-dimensional
transverse model. The selected point can be a boundary point. -/
structure OpenProductLineSlice (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (D : ModelWithCorners ℝ G L) (W P T : Type)
    [TopologicalSpace W] [TopologicalSpace P] [TopologicalSpace T]
    [ChartedSpace H W] [ChartedSpace K P] [ChartedSpace L T] where
  region : Opens W
  point : T
  identify : (P × T) ≃ₘ^∞⟮J.prod D, I⟯ region
  line : ℝ ≃L[ℝ] G

/-- The inclusion of the selected product slice. -/
def OpenProductLineSlice.inclusion (C : OpenProductLineSlice I J D W P T) : C(P, W) :=
  ⟨fun p => (C.identify (p, C.point)).val,
    continuous_subtype_val.comp (C.identify.continuous.comp (continuous_id.prodMk continuous_const))⟩

/-- The full ambient tangent space at the slice consists of the tangent
directions of the slice and the transverse line. -/
def OpenProductLineSlice.tangentLift (C : OpenProductLineSlice I J D W P T) (p : P) :
    (F × ℝ) ≃L[ℝ] E :=
  (ContinuousLinearEquiv.refl ℝ F).prodCongr C.line |>.trans
    ((isLocalDiffeomorph_inclusion_comp_diffeomorph C.region C.identify).mfderivToContinuousLinearEquiv
      (by simp) (p, C.point))

/-- The product tangent isomorphism transports continuous vector fields
along maps into the slice. -/
theorem OpenProductLineSlice.continuous_tangentLift (C : OpenProductLineSlice I J D W P T)
    {Y : Type*} [TopologicalSpace Y] (f : Y → P) (v : ∀ y, TangentSpace J (f y))
    (hv : Continuous (fun y => TotalSpace.mk' F (f y) (v y)))
    (r : Y → ℝ) (hr : Continuous r) :
    Continuous (fun y => (TotalSpace.mk' E (C.inclusion (f y))
      (C.tangentLift (f y) (v y, r y)) : TangentBundle I W)) := by
  let g : P × T → W := Subtype.val ∘ C.identify
  have hg : ContMDiff (J.prod D) I ∞ g := contMDiff_subtype_val.comp C.identify.contMDiff
  have hT := hg.continuous_tangentMap (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hRight : Continuous (fun y => (TotalSpace.mk' G C.point (C.line (r y)) : TangentBundle D T)) :=
    (FiberBundle.totalSpaceMk_isInducing G (TangentSpace (M := T) D) C.point).continuous.comp
      (C.line.continuous.comp hr)
  have hProd : Continuous (fun y => (TotalSpace.mk' (F × G) (f y, C.point) (v y, C.line (r y)) :
      TangentBundle (J.prod D) (P × T))) :=
    (contMDiff_equivTangentBundleProd_symm (I := J) (I' := D) (n := ∞)).continuous.comp
      (hv.prodMk hRight)
  exact hT.comp hProd

/-- In a one-sided boundary collar, select the slice at coordinate zero.
The half-line's tangent space is still a full real line. -/
def OpenProductLineSlice.ofBoundaryCollar
    (region : Opens W) (interval : Opens (EuclideanHalfSpace 1)) (hZero : 0 ∈ interval)
    (identify : (P × interval) ≃ₘ^∞⟮J.prod (𝓡∂ 1), I⟯ region) :
    OpenProductLineSlice I J (𝓡∂ 1) W P interval where
  region := region
  point := ⟨0, hZero⟩
  identify := identify
  line := (PiLp.equivOfUnique (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 1 => ℝ)).symm

end

end Uniruledness.AbelianCover
