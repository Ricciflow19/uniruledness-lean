import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Uniruledness.AbelianCover.NormalizationComplexDeckCovering
import Uniruledness.AbelianCover.NormalizationExceptionalWallEmbedding
import Uniruledness.AbelianCover.NormalizationExceptionalWallHolomorphic

/-!
# The analytic deck action and the twenty-seven lifted wall spheres
-/

namespace Uniruledness.AbelianCover

open Set Topology Uniruledness.AppendixA
open scoped ContDiff LinearAlgebra.Projectivization Manifold OnePoint

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev G := NormalizationComplexDeckGroup

local instance normalizationDeckWalls_charted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

local instance normalizationDeckWalls_analytic : IsManifold (𝓘(ℂ, V)) ω Z :=
  normalizationComplexPoints_isManifold

set_option maxRecDepth 3072 in
set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The diagonal deck action is holomorphic on the normalization, including
in charts centered at ramification points. -/
theorem normalizationComplexDeck_contMDiff (g : G) :
    ContMDiff (𝓘(ℂ, V)) (𝓘(ℂ, V)) ω (fun q : Z => g • q) := by
  intro q
  let φ (p : Z) := g • p
  let A := (normalizationComplexPoint_has_analyticChart q).choose
  let B := (normalizationComplexPoint_has_analyticChart (φ q)).choose
  have hA : q ∈ A.chart.source := (normalizationComplexPoint_has_analyticChart q).choose_spec
  have hB : φ q ∈ B.chart.source := (normalizationComplexPoint_has_analyticChart (φ q)).choose_spec
  have hφ : Continuous φ := continuous_const_smul g
  have hAt : φ (A.chart.symm (A.chart q)) ∈ B.chart.source := by rwa [A.chart.left_inv hA]
  have hLocal := A.transition_analyticAt_of_diagonal B φ hφ (homogeneousMultiplier g)
    (normalizationComplexDeck_proj g) (fun _ => rfl) (A.chart q) (A.chart.map_source hA) hAt
  apply (contMDiffAt_iff_of_mem_maximalAtlas A.mem_maximalAtlas B.mem_maximalAtlas hA hB).mpr
  exact ⟨hφ.continuousAt, hLocal.contDiffAt.contDiffWithinAt⟩

/-- The affine holomorphic wall parameter on the sheet labeled by a deck element. -/
def normalizationExceptionalWallDeckAffineLift (g : G) (e : Fin 2) : C(ℂ, Z) :=
  (⟨fun q => g • q, continuous_const_smul g⟩ : C(Z, Z)).comp (normalizationExceptionalWallAffineLift e)

/-- The wall lifts on all the sheets are holomorphic. -/
theorem normalizationExceptionalWallDeckAffineLift_contMDiff (g : G) (e : Fin 2) :
    ContMDiff (𝓘(ℂ, ℂ)) (𝓘(ℂ, V)) ω (normalizationExceptionalWallDeckAffineLift g e) := by
  let φ : Z → Z := fun p => g • p
  let L : ℂ → Z := normalizationExceptionalWallAffineLift e
  have hφ : ContMDiff (𝓘(ℂ, V)) (𝓘(ℂ, V)) ω φ := normalizationComplexDeck_contMDiff g
  have hL : ContMDiff (𝓘(ℂ, ℂ)) (𝓘(ℂ, V)) ω L := normalizationExceptionalWallAffineLift_contMDiff e
  change ContMDiff (𝓘(ℂ, ℂ)) (𝓘(ℂ, V)) ω (φ ∘ L)
  exact ContMDiff.comp (f := L) (g := φ) hφ hL

/-- The whole compact wall sphere on a sheet labeled by a deck element. -/
def normalizationExceptionalWallDeckSphere (g : G) : C(OnePoint ℂ, Z) :=
  (⟨fun q => g • q, continuous_const_smul g⟩ : C(Z, Z)).comp normalizationExceptionalWallSphere

private theorem exceptionalWallSphere_projection_injective :
    Function.Injective (normalizationComplexProjection ∘ normalizationExceptionalWallSphere) := by
  intro z w h
  have hRad : (normalizationExceptionalWallSphere z).val.2 = (normalizationExceptionalWallSphere w).val.2 := by
    induction z using OnePoint.rec <;> induction w using OnePoint.rec <;>
      simp only [normalizationExceptionalWallSphere_coe, normalizationExceptionalWallSphere_infty] <;> rfl
  apply normalizationExceptionalWallSphere_injective
  exact Subtype.ext (Prod.ext (congrArg Subtype.val h) hRad)

private theorem exceptionalWallSphere_unramified (z : OnePoint ℂ) :
    normalizationComplexProjection (normalizationExceptionalWallSphere z) ∈ toricComplexBranchComplement := by
  induction z using OnePoint.rec with
  | infty =>
    rw [normalizationExceptionalWallSphere_infty]
    exact normalizationExceptionalWallAffineLift_unramified 1 0
  | coe z =>
    rw [normalizationExceptionalWallSphere_coe]
    exact normalizationExceptionalWallAffineLift_unramified 0 z

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Distinct deck translates of the unramified exceptional wall sphere
have disjoint images. -/
theorem normalizationExceptionalWallDeckSphere_disjoint_ranges {g h : G} (hgh : g ≠ h) :
    Disjoint (range (normalizationExceptionalWallDeckSphere g))
      (range (normalizationExceptionalWallDeckSphere h)) := by
  refine Set.disjoint_left.mpr ?_
  rintro q ⟨z, hz⟩ ⟨w, hw⟩
  have hEq : g • normalizationExceptionalWallSphere z = h • normalizationExceptionalWallSphere w := hz.trans hw.symm
  have hProj := congrArg normalizationComplexProjection hEq
  rw [normalizationComplexDeck_proj, normalizationComplexDeck_proj] at hProj
  obtain rfl := exceptionalWallSphere_projection_injective hProj
  let x := normalizationExceptionalWallSphere z
  have hFix : (h⁻¹ * g) • x = x := by
    rw [mul_smul, show g • x = h • x from hEq, ← mul_smul, inv_mul_cancel, one_smul]
  have hOne := normalizationComplexDeck_eq_one_of_smul_eq_self (h⁻¹ * g) x (exceptionalWallSphere_unramified z) hFix
  apply hgh
  simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_one] using congrArg (fun a : G => h * a) hOne

/-- Every lifted sphere is embedded as a closed subset of the normalization. -/
theorem normalizationExceptionalWallDeckSphere_isClosedEmbedding (g : G) :
    IsClosedEmbedding (normalizationExceptionalWallDeckSphere g) := by
  letI : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) := complexProjectivization_t2Space ToricHomogeneousIndex
  letI : T2Space (ℙ ℂ (Fin 4 → ℂ)) := complexProjectivization_t2Space (Fin 4)
  apply (normalizationExceptionalWallDeckSphere g).continuous.isClosedEmbedding
  intro z w h
  apply normalizationExceptionalWallSphere_injective
  have h' := congrArg (fun q : Z => g⁻¹ • q) h
  change g⁻¹ • (g • normalizationExceptionalWallSphere z) = g⁻¹ • (g • normalizationExceptionalWallSphere w) at h'
  simpa only [← mul_smul, inv_mul_cancel, one_smul] using h'

end

end Uniruledness.AbelianCover
