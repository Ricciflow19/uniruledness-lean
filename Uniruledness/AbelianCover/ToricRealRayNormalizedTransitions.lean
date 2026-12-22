import Uniruledness.AbelianCover.ToricRealRayNormalizedCharts
import Uniruledness.AbelianCover.ToricRealSignFixedDecomposition

/-!
# The normalized transition functions of the real normal lines have values in ±1
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev D (r : Fin 6) := ↥(toricRealRayDivisor r)
private abbrev N (r : Fin 6) := ↥(toricRealRayNeighborhood r)
private abbrev RayChart (r : Fin 6) := {p : MaximalChart × Fin 3 // chartFacet p.1 p.2 = r}

/-- The fiber coefficient in overlapping unit-normalized product charts. -/
def ToricRealRayNormData.normalizedTransition {r : Fin 6} (A : ToricRealRayNormData r)
    (a b : RayChart r) (p : D r) : ℝ :=
  (A.factor b p / A.factor a p) * toricRealRayTransition a.val.1 b.val.1 a.val.2 b.val.2 p

/-- The normalized chart transition acts fiberwise by its base-dependent scalar. -/
theorem ToricRealRayNormData.normalizedTransition_formula {r : Fin 6} (A : ToricRealRayNormData r)
    (a b : RayChart r) (q : N r) (ha : q ∈ (A.normalizedChart a).source)
    (hb : q ∈ (A.normalizedChart b).source) :
    (A.normalizedChart b q).2 =
      A.normalizedTransition a b (toricRealRayProjection r q) * (A.normalizedChart a q).2 := by
  have ha' : q.val ∈ (toricRealVertexChart a.val.1).source := by rwa [A.normalizedChart_source] at ha
  have hb' : q.val ∈ (toricRealVertexChart b.val.1).source := by rwa [A.normalizedChart_source] at hb
  have hp : toricRealRayProjection r q ∈ (toricRealRayDivisorChart r a).source :=
    (toricRealRayProjection_mem_chart_iff r a.val.1 a.val.2 a.property q).mpr ha'
  have hNZ := ne_of_gt (A.factor_pos a _ hp)
  rw [A.normalizedChart_apply, A.normalizedChart_apply]
  simp only [ToricRealRayNormData.normalizedTransition]
  rw [toricRealRayTransition_formula r a.val.1 b.val.1 a.val.2 b.val.2 a.property b.property q ha' hb']
  field_simp

/-- The normalized transition scalar has square one at every overlapping
base point, including the zero section. -/
theorem ToricRealRayNormData.normalizedTransition_sq {r : Fin 6} (A : ToricRealRayNormData r)
    (a b : RayChart r) (p : D r)
    (ha : p ∈ (toricRealRayDivisorChart r a).source)
    (hb : p ∈ (toricRealRayDivisorChart r b).source) :
    A.normalizedTransition a b p ^ 2 = 1 := by
  let c := A.normalizedChart a
  have hT : (p, (1 : ℝ)) ∈ c.target := by rw [A.normalizedChart_target]; exact ha
  let q := c.symm (p, 1)
  have hS : q ∈ c.source := c.map_target hT
  have hBack : c q = (p, 1) := c.right_inv hT
  have hBase : toricRealRayProjection r q = p := congrArg Prod.fst hBack
  have hB : q ∈ (A.normalizedChart b).source := by
    rw [A.normalizedChart_source]
    exact (toricRealRayProjection_mem_chart_iff r b.val.1 b.val.2 b.property q).mp (hBase.symm ▸ hb)
  have h := A.normalizedTransition_formula a b q hS hB
  change (A.normalizedChart b q).2 = A.normalizedTransition a b (toricRealRayProjection r q) * (c q).2 at h
  rw [hBase, hBack, mul_one] at h
  have hSq : A.squared q = 1 := by
    rw [A.normalizedChart_squared a q hS, hBack]
    norm_num
  rw [← h, ← A.normalizedChart_squared b q hB, hSq]

/-- The only possible normalized line transitions are the identity and reflection. -/
theorem ToricRealRayNormData.normalizedTransition_eq_one_or_neg_one {r : Fin 6} (A : ToricRealRayNormData r)
    (a b : RayChart r) (p : D r)
    (ha : p ∈ (toricRealRayDivisorChart r a).source)
    (hb : p ∈ (toricRealRayDivisorChart r b).source) :
    A.normalizedTransition a b p = 1 ∨ A.normalizedTransition a b p = -1 := by
  have h := A.normalizedTransition_sq a b p ha hb
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (by norm_num : (1 : ℝ) = 1 ^ 2))

/-- The transition scalar is continuous on its actual base overlap. -/
theorem ToricRealRayNormData.normalizedTransition_continuousOn {r : Fin 6} (A : ToricRealRayNormData r)
    (a b : RayChart r) : ContinuousOn (A.normalizedTransition a b)
    ((toricRealRayDivisorChart r a).source ∩ (toricRealRayDivisorChart r b).source) := by
  let S := (toricRealRayDivisorChart r a).source ∩ (toricRealRayDivisorChart r b).source
  let c := A.normalizedChart a
  let d := A.normalizedChart b
  let g (p : D r) := c.symm (p, (1 : ℝ))
  have hIn (p : D r) (hp : p ∈ S) : (p, (1 : ℝ)) ∈ c.target := by
    rw [A.normalizedChart_target]
    exact hp.1
  have hG : ContinuousOn g S := c.symm.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hIn
  have hBase (p : D r) (hp : p ∈ S) : toricRealRayProjection r (g p) = p :=
    congrArg Prod.fst (c.right_inv (hIn p hp))
  have hB (p : D r) (hp : p ∈ S) : g p ∈ d.source := by
    rw [A.normalizedChart_source]
    exact (toricRealRayProjection_mem_chart_iff r b.val.1 b.val.2 b.property (g p)).mp
      ((hBase p hp).symm ▸ hp.2)
  have hVal (p : D r) (hp : p ∈ S) : (d (g p)).2 = A.normalizedTransition a b p := by
    have h := A.normalizedTransition_formula a b (g p) (c.map_target (hIn p hp)) (hB p hp)
    change (d (g p)).2 = A.normalizedTransition a b (toricRealRayProjection r (g p)) * (c (g p)).2 at h
    rw [hBase p hp, show c (g p) = (p, 1) from c.right_inv (hIn p hp), mul_one] at h
    exact h
  apply (continuous_snd.comp_continuousOn (d.continuousOn.comp hG hB)).congr
  intro p hp
  exact (hVal p hp).symm

/-- In ordinary neighborhoods of overlap points the normalized transition
sign is locally constant. -/
theorem ToricRealRayNormData.normalizedTransition_eventually_const {r : Fin 6} (A : ToricRealRayNormData r)
    (a b : RayChart r) (p : D r)
    (ha : p ∈ (toricRealRayDivisorChart r a).source)
    (hb : p ∈ (toricRealRayDivisorChart r b).source) :
    ∀ᶠ q in 𝓝 p,
      q ∈ (toricRealRayDivisorChart r a).source ∧ q ∈ (toricRealRayDivisorChart r b).source ∧
      A.normalizedTransition a b q = A.normalizedTransition a b p := by
  let S := (toricRealRayDivisorChart r a).source ∩ (toricRealRayDivisorChart r b).source
  have hOpen : IsOpen S := (toricRealRayDivisorChart r a).open_source.inter (toricRealRayDivisorChart r b).open_source
  have hp : p ∈ S := ⟨ha, hb⟩
  have hC := (A.normalizedTransition_continuousOn a b).continuousAt (hOpen.mem_nhds hp)
  have hNear := hC.eventually (Metric.isOpen_ball.eventually_mem
    (Metric.mem_ball_self zero_lt_one : A.normalizedTransition a b p ∈ Metric.ball (A.normalizedTransition a b p) 1))
  filter_upwards [hOpen.eventually_mem hp, hNear] with q hq hClose
  refine ⟨hq.1, hq.2, ?_⟩
  rcases A.normalizedTransition_eq_one_or_neg_one a b p ha hb with hP | hP <;>
    rcases A.normalizedTransition_eq_one_or_neg_one a b q hq.1 hq.2 with hQ | hQ
  · rw [hP, hQ]
  · norm_num [hP, hQ, Metric.mem_ball, Real.dist_eq] at hClose
  · norm_num [hP, hQ, Metric.mem_ball, Real.dist_eq] at hClose
  · rw [hP, hQ]

/-- In the unit-normalized line charts the actual toric sign action is
multiplication by minus one in the fiber. -/
theorem ToricRealRayNormData.normalizedChart_sign {r : Fin 6} (A : ToricRealRayNormData r)
    (hr : r = 0 ∨ r = 5) (a : RayChart r) (q : N r) (hq : q ∈ (A.normalizedChart a).source) :
    A.normalizedChart a (toricRealRayScale r (-1) q) =
      ((A.normalizedChart a q).1, -(A.normalizedChart a q).2) := by
  have hq' : q.val ∈ (toricRealVertexChart a.val.1).source := by rwa [A.normalizedChart_source] at hq
  let i := a.val.1
  let k := a.val.2
  let z := toricRealVertexChart i q.val
  have he : toricRealVertexMap i z = q.val := (toricRealVertexChart i).left_inv hq'
  have h : q = ⟨toricRealVertexMap i z, ⟨i, k, z, a.property, rfl⟩⟩ := Subtype.ext he.symm
  have hScale : (toricRealRayScale r (-1) q).val = toricRealVertexMap i (realRayScaleCoordinates k (-1) z) :=
    (congrArg (fun q => (toricRealRayScale r (-1) q).val) h).trans (toricRealRayScale_vertex r (-1) i k z a.property)
  have hZ : toricRealVertexChart i (toricRealRayScale r (-1) q).val k = -z k := by
    rw [hScale]
    have hC : toricRealVertexChart i (toricRealVertexMap i (realRayScaleCoordinates k (-1) z)) = realRayScaleCoordinates k (-1) z :=
      (toricRealVertexChart i).right_inv (by simp)
    rw [hC]
    simp [realRayScaleCoordinates]
  rw [A.normalizedChart_apply, A.normalizedChart_apply, toricRealRayProjection_scale]
  apply Prod.ext
  · rfl
  · change A.factor a (toricRealRayProjection r q) * toricRealVertexChart i (toricRealRayScale r (-1) q).val k =
      -(A.factor a (toricRealRayProjection r q) * z k)
    rw [hZ, mul_neg]

end

end Uniruledness.AbelianCover
