import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Uniruledness.AbelianCover.FermatTranslationManifold

/-!
# The translation metric on the Fermat curve
-/

namespace Uniruledness.AbelianCover

open Bundle Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev E := fermatProjectiveComplexCurve
private abbrev I := 𝓘(ℝ, ℂ)

local instance : ChartedSpace ℂ E := fermatTranslationChartedSpace
local instance : IsManifold I ω E := fermatTranslationChartedSpace_isManifold ℝ

private abbrev V := TangentSpace (M := E) I

local instance (x : E) : NormedAddCommGroup (V x) :=
  inferInstanceAs (NormedAddCommGroup ℂ)

local instance (x : E) : InnerProductSpace ℝ (V x) :=
  inferInstanceAs (InnerProductSpace ℝ ℂ)

set_option backward.isDefEq.respectTransparency false in
theorem fermatTangentTrivialization_symm (x y : E) (hy : y ∈ (chartAt ℂ x).source) (v : ℂ) :
    (trivializationAt ℂ V x).symm y v = v := by
  have hb : y ∈ (trivializationAt ℂ V x).baseSet := hy
  have h := Bundle.Trivialization.symmL_apply (R := ℝ) (trivializationAt ℂ V x) hb v
  refine h.symm.trans ?_
  rw [TangentBundle.symmL_trivializationAt_eq_core hb]
  change tangentCoordChange I x y y v = v
  rw [fermatTangentCoordChange_eq_id x y y hy (mem_chart_source ℂ y)]
  rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The model Euclidean scalar product gives a smooth Riemannian
metric on the actual tangent bundle of the projective Fermat curve. -/
theorem fermatTranslationRiemannianBundle : IsContMDiffRiemannianBundle I ω ℂ V := by
  let g : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ
  refine ⟨fun _ => g, fun x => ?_, fun _ _ _ => rfl⟩
  rw [contMDiffAt_section_iff]
  apply (contMDiffAt_const (c := g)).congr_of_eventuallyEq
  filter_upwards [(chartAt ℂ x).open_source.eventually_mem (mem_chart_source ℂ x)] with y hy
  rw [hom_trivializationAt_apply]
  ext v w
  have hb : y ∈ (trivializationAt ℂ V x).baseSet := hy
  have hTriv : y ∈ (trivializationAt ℝ (Bundle.Trivial E ℝ) x).baseSet := by
    change y ∈ (Set.univ : Set E)
    trivial
  rw [inCoordinates_apply_eq₂ hb hb hTriv]
  simp only [fermatTangentTrivialization_symm x y hy, Bundle.Trivialization.linearMapAt_apply,
    ite_eq_left hTriv]
  rfl

end

end Uniruledness.AbelianCover
