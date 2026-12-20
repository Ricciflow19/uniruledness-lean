import Uniruledness.AbelianCover.ToricRealRayFiberNorm

/-!
# Unit-normalized real toric line-neighborhood product charts
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology Uniruledness.AppendixA
open scoped ContDiff Topology Manifold

noncomputable section

private abbrev R := ↥toricRealPoints
private abbrev D (r : Fin 6) := ↥(toricRealRayDivisor r)
private abbrev N (r : Fin 6) := ↥(toricRealRayNeighborhood r)
private abbrev RayChart (r : Fin 6) := {p : MaximalChart × Fin 3 // chartFacet p.1 p.2 = r}

theorem ToricRealRayNormData.coefficient_continuousOn {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) :
    ContinuousOn (A.coefficient a) (toricRealRayDivisorChart r a).source := by
  let c := toricRealRayDivisorChart r a
  have h := (A.coefficient_contDiff a).continuous.comp_continuousOn c.continuousOn
  apply h.congr
  intro p hp
  change A.coefficient a p = A.coefficient a (c.symm (c p))
  rw [c.left_inv hp]

/-- The squared norm is continuous on the entire actual line neighborhood. -/
theorem ToricRealRayNormData.squared_continuous {r : Fin 6} (A : ToricRealRayNormData r) :
    Continuous A.squared := by
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨i, k, z, hk, he⟩ := q.property
  let a : RayChart r := ⟨(i, k), hk⟩
  let c := toricRealVertexChart i
  let S : Set (N r) := Subtype.val ⁻¹' c.source
  have hq : q ∈ S := by
    change q.val ∈ c.source
    rw [← he]
    exact c.map_target (by simp [c])
  have hOpen : IsOpen S := c.open_source.preimage continuous_subtype_val
  have hC : ContinuousOn (fun p : N r => c p.val k) S :=
    (continuous_apply k).comp_continuousOn
      (c.continuousOn.comp continuous_subtype_val.continuousOn fun _ hp => hp)
  have hCoeff : ContinuousOn (fun p : N r => A.coefficient a (toricRealRayProjection r p)) S :=
    (A.coefficient_continuousOn a).comp (toricRealRayProjection_continuous r).continuousOn
      (fun p hp => (toricRealRayProjection_mem_chart_iff r i k hk p).mpr hp)
  have hExpr : ContinuousOn (fun p : N r => (c p.val k) ^ 2 * A.coefficient a (toricRealRayProjection r p)) S :=
    (hC.pow 2).mul hCoeff
  have hEq : A.squared =ᶠ[𝓝 q] (fun p : N r => (c p.val k) ^ 2 * A.coefficient a (toricRealRayProjection r p)) := by
    filter_upwards [hOpen.eventually_mem hq] with p hp
    exact A.squared_eq a p hp
  exact (hExpr.continuousAt (hOpen.mem_nhds hq)).congr_of_eventuallyEq hEq

/-- The positive square-root factor used to normalize the real normal line. -/
def ToricRealRayNormData.factor {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) (p : D r) : ℝ :=
    Real.sqrt (A.coefficient a p)

theorem ToricRealRayNormData.factor_pos {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r)
    (p : D r) (hp : p ∈ (toricRealRayDivisorChart r a).source) : 0 < A.factor a p :=
  Real.sqrt_pos.2 (A.coefficient_pos a p hp)

theorem ToricRealRayNormData.factor_sq {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r)
    (p : D r) (hp : p ∈ (toricRealRayDivisorChart r a).source) : A.factor a p ^ 2 = A.coefficient a p :=
  Real.sq_sqrt (A.coefficient_pos a p hp).le

theorem ToricRealRayNormData.factor_continuousOn {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) :
    ContinuousOn (A.factor a) (toricRealRayDivisorChart r a).source :=
  Real.continuous_sqrt.comp_continuousOn (A.coefficient_continuousOn a)

/-- On the open chart of the compact divisor, rescale its normal real
coordinate by the positive square root of the local norm coefficient. -/
def ToricRealRayNormData.normalizeProduct {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) :
    OpenPartialHomeomorph (D r × ℝ) (D r × ℝ) := by
  let S : Set (D r × ℝ) := Prod.fst ⁻¹' (toricRealRayDivisorChart r a).source
  let f (p : D r × ℝ) := (p.1, A.factor a p.1 * p.2)
  let g (p : D r × ℝ) := (p.1, p.2 / A.factor a p.1)
  have hC : ContinuousOn (fun p : D r × ℝ => A.factor a p.1) S :=
    (A.factor_continuousOn a).comp continuous_fst.continuousOn (fun _ hp => hp)
  have hOpen : IsOpen S := (toricRealRayDivisorChart r a).open_source.preimage continuous_fst
  refine
    { toFun := f
      invFun := g
      source := S
      target := S
      map_source' := fun _ hp => hp
      map_target' := fun _ hp => hp
      left_inv' := ?_
      right_inv' := ?_
      open_source := hOpen
      open_target := hOpen
      continuousOn_toFun := continuous_fst.continuousOn.prodMk (hC.mul continuous_snd.continuousOn)
      continuousOn_invFun := continuous_fst.continuousOn.prodMk
        (continuous_snd.continuousOn.div hC (fun p hp => ne_of_gt (A.factor_pos a p.1 hp))) }
  · intro p hp
    apply Prod.ext
    · rfl
    change A.factor a p.1 * p.2 / A.factor a p.1 = p.2
    rw [mul_comm, mul_div_cancel_right₀ _ (ne_of_gt (A.factor_pos a p.1 hp))]
  · intro p hp
    apply Prod.ext
    · rfl
    change A.factor a p.1 * (p.2 / A.factor a p.1) = p.2
    rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt (A.factor_pos a p.1 hp))]

/-- The normalized product chart of an actual toric line neighborhood. -/
def ToricRealRayNormData.normalizedChart {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) :
    OpenPartialHomeomorph (N r) (D r × ℝ) :=
  (toricRealRayProductChart r a.val.1 a.val.2 a.property).trans (A.normalizeProduct a)

theorem ToricRealRayNormData.normalizedChart_apply {r : Fin 6} (A : ToricRealRayNormData r)
    (a : RayChart r) (q : N r) :
    A.normalizedChart a q = (toricRealRayProjection r q,
      A.factor a (toricRealRayProjection r q) * toricRealVertexChart a.val.1 q.val a.val.2) := rfl

theorem ToricRealRayNormData.normalizedChart_source {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) :
    (A.normalizedChart a).source = Subtype.val ⁻¹' (toricRealVertexChart a.val.1).source := by
  ext q
  change (q.val ∈ (toricRealVertexChart a.val.1).source ∧
    (toricRealRayProjection r q).val ∈ (toricRealVertexChart a.val.1).source) ↔ _
  exact ⟨And.left, fun h => ⟨h, (toricRealRayProjection_mem_chart_iff r a.val.1 a.val.2 a.property q).mpr h⟩⟩

theorem ToricRealRayNormData.normalizedChart_target {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) :
    (A.normalizedChart a).target = Prod.fst ⁻¹' (toricRealRayDivisorChart r a).source := by
  ext p
  change (p.1 ∈ (toricRealRayDivisorChart r a).source ∧
    p.1 ∈ (toricRealRayDivisorChart r a).source) ↔ _
  exact and_self_iff

/-- Squaring the unit-normalized coordinate gives the global norm exactly. -/
theorem ToricRealRayNormData.normalizedChart_squared {r : Fin 6} (A : ToricRealRayNormData r)
    (a : RayChart r) (q : N r) (hq : q ∈ (A.normalizedChart a).source) :
    A.squared q = (A.normalizedChart a q).2 ^ 2 := by
  have hq' : q.val ∈ (toricRealVertexChart a.val.1).source := by
    rwa [A.normalizedChart_source] at hq
  have hp : toricRealRayProjection r q ∈ (toricRealRayDivisorChart r a).source :=
    (toricRealRayProjection_mem_chart_iff r a.val.1 a.val.2 a.property q).mpr hq'
  rw [A.normalizedChart_apply, A.squared_eq a q hq']
  change _ = (A.factor a (toricRealRayProjection r q) * toricRealVertexChart a.val.1 q.val a.val.2) ^ 2
  rw [mul_pow, A.factor_sq a _ hp, mul_comm]

/-- A unit-normalized chart's inverse gives the prescribed base point
and a vector whose squared norm is the square of the prescribed fiber coordinate. -/
theorem ToricRealRayNormData.normalizedChart_inverse_values {r : Fin 6} (A : ToricRealRayNormData r)
    (a : RayChart r) (p : D r × ℝ) (hp : p ∈ (A.normalizedChart a).target) :
    toricRealRayProjection r ((A.normalizedChart a).symm p) = p.1 ∧
      A.squared ((A.normalizedChart a).symm p) = p.2 ^ 2 := by
  let c := A.normalizedChart a
  have h := c.right_inv hp
  have hBase : toricRealRayProjection r (c.symm p) = p.1 := congrArg Prod.fst h
  have hSq := A.normalizedChart_squared a (c.symm p) (c.map_target hp)
  change A.squared (c.symm p) = (c (c.symm p)).2 ^ 2 at hSq
  rw [h] at hSq
  exact ⟨hBase, hSq⟩

end

end Uniruledness.AbelianCover
