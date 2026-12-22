import Uniruledness.AbelianCover.ToricPolynomialChartOverGround
import Uniruledness.AbelianCover.ToricCurveChowGeneration

/-!
# Principal cycles on closed integral surfaces, evaluated in their actual charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

variable {A B : Scheme.{u}} (j : A ⟶ toricScheme K) [IsOpenImmersion j]
    (i : B ⟶ A) [IsClosedImmersion i]
    (S : ToricIntegralClosedSurface K) (l : B ⟶ S.toScheme)
    (hComp : l ≫ S.inclusion = i ≫ j)
    (hRange : Set.range l = S.inclusion ⁻¹' Set.range j)

include hComp in
/-- The ambient principal cycle of a surface has its intrinsic order
as coefficient at each actual chart point. -/
theorem toricSurfacePrincipalCycle_apply_chart
    (v : letI := S.integral; S.toScheme.functionField) (q : B) :
    letI := S.integral
    letI := S.noetherian
    toricSurfacePrincipalCycle K S v (j (i q)) = Scheme.ord v (l q) := by
  letI := S.integral
  letI := S.noetherian
  letI := S.closedImmersion
  have h := congrArg (fun f : B ⟶ toricScheme K => f q) hComp
  change S.inclusion (l q) = j (i q) at h
  rw [← h]
  exact closedImmersion_cycle_map_apply_image S.inclusion
    (residueDegree_one_closedImmersion S.inclusion) (rationalFunctionCycle v) (l q)

include hComp hRange in
/-- In the ambient chart, the principal cycle of the closed surface
vanishes away from the image of its closed affine chart subscheme. -/
theorem toricSurfacePrincipalCycle_apply_chart_outside
    (v : letI := S.integral; S.toScheme.functionField) (p : A) (hp : p ∉ Set.range i) :
    toricSurfacePrincipalCycle K S v (j p) = 0 := by
  letI := S.integral
  letI := S.noetherian
  letI := S.closedImmersion
  apply closedImmersion_cycle_map_apply_outside S.inclusion
  rintro ⟨x,hx⟩
  have hX : x ∈ Set.range l := by
    rw [hRange]
    exact ⟨p,hx.symm⟩
  obtain ⟨q,rfl⟩ := hX
  have h := congrArg (fun f : B ⟶ toricScheme K => f q) hComp
  change S.inclusion (l q) = j (i q) at h
  exact hp ⟨q,j.isOpenEmbedding.injective (h.symm.trans hx)⟩

open Classical in
include hComp hRange in
/-- If a principal divisor isolates a point on a surface's open
chart, its pushed cycle isolates the corresponding ambient chart point. -/
theorem toricSurfacePrincipalCycle_apply_chart_indicator
    (v : letI := S.integral; S.toScheme.functionField) (q₀ : B)
    (h : letI := S.integral; letI := S.noetherian
      ∀ q : B, Scheme.ord v (l q) = if q = q₀ then 1 else 0) (p : A) :
    toricSurfacePrincipalCycle K S v (j p) = if p = i q₀ then 1 else 0 := by
  by_cases hp : p ∈ Set.range i
  · obtain ⟨q,rfl⟩ := hp
    rw [toricSurfacePrincipalCycle_apply_chart K j i S l hComp v q,h q]
    have he : i q = i q₀ ↔ q = q₀ := i.isClosedEmbedding.injective.eq_iff
    simp [he]
  · rw [toricSurfacePrincipalCycle_apply_chart_outside K j i S l hComp hRange v p hp,
      if_neg (fun he => hp ⟨q₀,he.symm⟩)]

end

end Uniruledness.AbelianCover
