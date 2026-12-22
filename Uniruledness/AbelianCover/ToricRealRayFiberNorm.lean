import Uniruledness.AbelianCover.ToricRealRayDivisorManifold
import Uniruledness.AbelianCover.FiniteSmoothChartPartition
import Uniruledness.AbelianCover.NormalizationRealIncidenceDeformation

/-!
# A smooth fiberwise squared norm for the actual toric ray line neighborhood
-/

namespace Uniruledness.AbelianCover

open Function Set Filter Topology Uniruledness.AppendixA
open scoped BigOperators ContDiff Topology Manifold LinearAlgebra.Projectivization

noncomputable section

private abbrev W := Fin 2 → ℝ
private abbrev U := Fin 3 → ℝ
private abbrev R := ↥toricRealPoints
private abbrev D (r : Fin 6) := ↥(toricRealRayDivisor r)
private abbrev N (r : Fin 6) := ↥(toricRealRayNeighborhood r)
private abbrev RayChart (r : Fin 6) := {p : MaximalChart × Fin 3 // chartFacet p.1 p.2 = r}

local instance : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) := complexProjectivization_t2Space ToricHomogeneousIndex
local instance (r : Fin 6) : Fintype (RayChart r) := Fintype.ofFinite _

private theorem divisorChart_cover (r : Fin 6) (p : D r) :
    ∃ a : RayChart r, p ∈ (toricRealRayDivisorChart r a).source := by
  obtain ⟨i, k, z, hk, _, he⟩ := p.property
  refine ⟨⟨(i, k), hk⟩, ?_⟩
  change p.val ∈ (toricRealVertexChart i).source
  rw [← he]
  exact (toricRealVertexChart i).map_target (by simp)

/-- The real ray divisor is compact in its closed-subset topology. -/
theorem toricRealRayDivisor_compactSpace (r : Fin 6) : CompactSpace (D r) := by
  letI : CompactSpace toricComplexPoints :=
    normalizationComplexProjection_surjective.compactSpace normalizationComplexProjection_continuous
  letI : CompactSpace R := isCompact_iff_compactSpace.mp toricRealPoints_isClosed.isCompact
  exact isCompact_iff_compactSpace.mp (toricRealRayDivisor_isClosed r).isCompact

/-- A partition of unity subordinate to the actual finite ray-divisor charts. -/
structure ToricRealRayNormData (r : Fin 6) where
  weight : RayChart r → D r → ℝ
  nonneg : ∀ a p, 0 ≤ weight a p
  sum_one : ∀ p, ∑ a, weight a p = 1
  support : ∀ a, tsupport (weight a) ⊆ (toricRealRayDivisorChart r a).source
  smooth : ∀ a b, ContDiffOn ℝ ∞ (fun z => weight b ((toricRealRayDivisorChart r a).symm z))
    (toricRealRayDivisorChart r a).target

/-- The compact smooth real ray divisor has such a subordinate partition of unity. -/
theorem toricRealRayNormData_exists (r : Fin 6) : Nonempty (ToricRealRayNormData r) := by
  letI := toricRealRayDivisor_compactSpace r
  letI := toricRealRayDivisorChartedSpace r
  letI := toricRealRayDivisor_isManifold r
  have hAtlas (a : RayChart r) : toricRealRayDivisorChart r a ∈ IsManifold.maximalAtlas (𝓘(ℝ, W)) ∞ (D r) :=
    (contDiffGroupoid ∞ (𝓘(ℝ, W))).subset_maximalAtlas (mem_range_self _)
  have hCover : (univ : Set (D r)) ⊆ ⋃ a, (toricRealRayDivisorChart r a).source := by
    intro p _
    obtain ⟨a, ha⟩ := divisorChart_cover r p
    exact mem_iUnion.mpr ⟨a, ha⟩
  obtain ⟨w, hn, hOne, hSupp, hSmooth⟩ :=
    exists_finite_smooth_chart_partition_infty (toricRealRayDivisorChart r) hAtlas hCover
  exact ⟨⟨w, hn, hOne, hSupp, hSmooth⟩⟩

/-- The squared norm of an actual ray-neighborhood point is obtained by
averaging the squares of its real local normal coordinates over its base point. -/
def ToricRealRayNormData.squared {r : Fin 6} (A : ToricRealRayNormData r) (q : N r) : ℝ :=
  ∑ a : RayChart r, A.weight a (toricRealRayProjection r q) *
    (toricRealVertexChart a.val.1 q.val a.val.2) ^ 2

/-- In each chart, the squared norm is a positive multiple of the square of
the normal coordinate. Its coefficient depends only on the zero-section point. -/
def ToricRealRayNormData.coefficient {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) (p : D r) : ℝ :=
  ∑ b : RayChart r, A.weight b p *
    (toricRealRayTransition a.val.1 b.val.1 a.val.2 b.val.2 p) ^ 2

private theorem weight_eq_zero {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) (p : D r)
    (hp : p ∉ (toricRealRayDivisorChart r a).source) : A.weight a p = 0 := by
  by_contra h
  exact hp (A.support a (subset_tsupport (f := A.weight a) h))

theorem ToricRealRayNormData.coefficient_pos {r : Fin 6} (A : ToricRealRayNormData r)
    (a : RayChart r) (p : D r) (hp : p ∈ (toricRealRayDivisorChart r a).source) :
    0 < A.coefficient a p := by
  classical
  have hExists : ∃ b : RayChart r, 0 < A.weight b p := by
    by_contra! h
    have hZ (b : RayChart r) : A.weight b p = 0 := le_antisymm (h b) (A.nonneg b p)
    have hOne := A.sum_one p
    simp only [hZ, Finset.sum_const_zero] at hOne
    exact zero_ne_one hOne
  obtain ⟨b, hb⟩ := hExists
  have hB : p ∈ (toricRealRayDivisorChart r b).source := by
    by_contra h
    exact (ne_of_gt hb) (weight_eq_zero A b p h)
  have hNZ := toricRealRayTransition_ne_zero r a.val.1 b.val.1 a.val.2 b.val.2 a.property b.property p hp hB
  apply Finset.sum_pos' (fun c _ => mul_nonneg (A.nonneg c p) (sq_nonneg _))
  exact ⟨b, Finset.mem_univ b, mul_pos hb (sq_pos_of_ne_zero hNZ)⟩

/-- In every shared-ray chart the actual globally averaged norm has the
precise fiberwise quadratic expression. -/
theorem ToricRealRayNormData.squared_eq {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) (q : N r)
    (hq : q.val ∈ (toricRealVertexChart a.val.1).source) :
    A.squared q = (toricRealVertexChart a.val.1 q.val a.val.2) ^ 2 * A.coefficient a (toricRealRayProjection r q) := by
  classical
  unfold ToricRealRayNormData.squared ToricRealRayNormData.coefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : toricRealRayProjection r q ∈ (toricRealRayDivisorChart r b).source
  · have hqB : q.val ∈ (toricRealVertexChart b.val.1).source :=
      (toricRealRayProjection_mem_chart_iff r b.val.1 b.val.2 b.property q).mp hb
    rw [toricRealRayTransition_formula r a.val.1 b.val.1 a.val.2 b.val.2 a.property b.property q hq hqB]
    ring
  · rw [weight_eq_zero A b _ hb]
    ring

/-- The norm is nonnegative throughout the actual ray neighborhood. -/
theorem ToricRealRayNormData.squared_nonneg {r : Fin 6} (A : ToricRealRayNormData r) (q : N r) :
    0 ≤ A.squared q := by
  classical
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (A.nonneg a _) (sq_nonneg _))

/-- The squared norm vanishes exactly on the real ray divisor. -/
theorem ToricRealRayNormData.squared_eq_zero_iff {r : Fin 6} (A : ToricRealRayNormData r) (q : N r) :
    A.squared q = 0 ↔ q.val ∈ toricRealRayDivisor r := by
  obtain ⟨i, k, z, hk, he⟩ := q.property
  let a : RayChart r := ⟨(i, k), hk⟩
  have hq : q.val ∈ (toricRealVertexChart i).source := he ▸ (toricRealVertexChart i).map_target (by simp)
  have hp : toricRealRayProjection r q ∈ (toricRealRayDivisorChart r a).source :=
    (toricRealRayProjection_mem_chart_iff r i k hk q).mpr hq
  have hPos := A.coefficient_pos a _ hp
  have hZ : toricRealVertexChart i q.val k = z k := by
    rw [← he]
    exact congrFun ((toricRealVertexChart i).right_inv (by simp)) k
  rw [A.squared_eq a q hq]
  change (toricRealVertexChart i q.val k) ^ 2 * A.coefficient a (toricRealRayProjection r q) = 0 ↔ _
  rw [hZ, mul_eq_zero, or_iff_left (ne_of_gt hPos), pow_eq_zero_iff (by decide : 2 ≠ 0), ← he, toricRealRayDivisor_vertex_iff]
  constructor
  · exact fun h => ⟨k, hk, h⟩
  · rintro ⟨l, hl, h⟩
    have e : l = k := chartFacet_injective i (hl.trans hk.symm)
    exact e ▸ h

/-- The actual globally defined norm is homogeneous under real scalar fiber multiplication. -/
theorem ToricRealRayNormData.squared_scale {r : Fin 6} (A : ToricRealRayNormData r) (t : ℝ) (q : N r) :
    A.squared (toricRealRayScale r t q) = t ^ 2 * A.squared q := by
  obtain ⟨i, k, z, hk, he⟩ := q.property
  let a : RayChart r := ⟨(i, k), hk⟩
  have hq : q.val ∈ (toricRealVertexChart i).source := he ▸ (toricRealVertexChart i).map_target (by simp)
  have h : q = ⟨toricRealVertexMap i z, ⟨i, k, z, hk, rfl⟩⟩ := Subtype.ext he.symm
  have hScaled : (toricRealRayScale r t q).val = toricRealVertexMap i (realRayScaleCoordinates k t z) :=
    (congrArg (fun q => (toricRealRayScale r t q).val) h).trans (toricRealRayScale_vertex r t i k z hk)
  have hS : (toricRealRayScale r t q).val ∈ (toricRealVertexChart i).source :=
    hScaled.symm ▸ (toricRealVertexChart i).map_target (by simp)
  have hZ : toricRealVertexChart i q.val k = z k := by
    rw [← he]
    exact congrFun ((toricRealVertexChart i).right_inv (by simp)) k
  have hW : toricRealVertexChart i (toricRealRayScale r t q).val k = t * z k := by
    rw [hScaled]
    have h' : toricRealVertexChart i (toricRealVertexMap i (realRayScaleCoordinates k t z)) = realRayScaleCoordinates k t z :=
      (toricRealVertexChart i).right_inv (by simp)
    rw [h']
    simp [realRayScaleCoordinates]
  rw [A.squared_eq a _ hS, A.squared_eq a _ hq, toricRealRayProjection_scale]
  change (toricRealVertexChart i (toricRealRayScale r t q).val k) ^ 2 * A.coefficient a (toricRealRayProjection r q) =
    t ^ 2 * ((toricRealVertexChart i q.val k) ^ 2 * A.coefficient a (toricRealRayProjection r q))
  rw [hW, hZ]
  ring

set_option maxHeartbeats 8000000 in
/-- In any divisor chart every coefficient of the subordinate quadratic
norm is a smooth positive function of the base coordinates. -/
theorem ToricRealRayNormData.coefficient_contDiff {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) :
    ContDiff ℝ ∞ (fun w => A.coefficient a ((toricRealRayDivisorChart r a).symm w)) := by
  classical
  apply contDiff_iff_contDiffAt.mpr
  intro w
  let p := (toricRealRayDivisorChart r a).symm w
  let i := a.val.1
  let k := a.val.2
  let C := toricRealRayDivisorChart r a
  have hBack (u : W) : (C.symm u).val = toricRealVertexMap i (realRayDivisorCoordinateInclusion k u) := rfl
  have hCoord (u : W) : toricRealVertexChart i (C.symm u).val = realRayDivisorCoordinateInclusion k u := by
    rw [hBack]
    exact (toricRealVertexChart i).right_inv (by simp)
  have hC : Continuous C.symm := continuousOn_univ.mp (by
    have h := C.symm.continuousOn
    change ContinuousOn C.symm C.target at h
    rw [show C.target = univ from rfl] at h
    exact h)
  unfold ToricRealRayNormData.coefficient
  apply ContDiffAt.sum
  intro b _
  let j := b.val.1
  let l := b.val.2
  by_cases hb : p ∈ (toricRealRayDivisorChart r b).source
  · have hR : toricRealVertexMap i (realRayDivisorCoordinateInclusion k w) ∈ range (toricRealVertexMap j) := by
      have hJ : p.val ∈ (toricRealVertexChart j).source := hb
      exact ⟨toricRealVertexChart j p.val, ((toricRealVertexChart j).left_inv hJ).trans (hBack w)⟩
    have hTransition : ContDiffAt ℝ ∞ (fun u => toricRealRayTransition i j k l (C.symm u)) w := by
      have hEq : (fun u => toricRealRayTransition i j k l (C.symm u)) =
          (fun u => ∏ m ∈ Finset.univ.erase k, realRayDivisorCoordinateInclusion k u m ^
            chartCoordinates i (dualCharacter j l) m) := by
        funext u
        unfold toricRealRayTransition
        rw [hCoord]
      rw [hEq]
      have hEach (m : Fin 3) (hm : m ∈ Finset.univ.erase k) :
          ContDiffAt ℝ ∞ (fun u => realRayDivisorCoordinateInclusion k u m ^
            chartCoordinates i (dualCharacter j l) m) w := by
        let n := chartCoordinates i (dualCharacter j l) m
        have hInc : ContDiff ℝ ∞ (realRayDivisorCoordinateInclusion k) :=
          (realRayCoordinateSplit k).symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
        have hFun : ContDiffAt ℝ ∞ (fun u => realRayDivisorCoordinateInclusion k u m) w :=
          ((ContinuousLinearMap.proj m : U →L[ℝ] ℝ).contDiff.comp hInc).contDiffAt
        change ContDiffAt ℝ ∞ (fun u => realRayDivisorCoordinateInclusion k u m ^ n) w
        cases hN : n with
        | ofNat t =>
            change ContDiffAt ℝ ∞ (fun u => realRayDivisorCoordinateInclusion k u m ^ (t : ℤ)) w
            simp only [zpow_natCast]
            exact hFun.pow t
        | negSucc t =>
            have hNeg : n < 0 := by rw [hN]; exact Int.negSucc_lt_zero t
            have hRemoved : chartFacet i m ∉ chartFacets j := by
              intro h
              obtain ⟨s, _, hs⟩ := Finset.mem_image.mp h
              have hExp : n = if s = l then 1 else 0 := by
                change rayPairing (chartFacet i m) (dualCharacter j l) = _
                rw [← hs, dualCharacter_pairing]
                by_cases hsl : s = l <;> simp [hsl, eq_comm]
              by_cases hsl : s = l <;> simp [hsl, hExp] at hNeg
            have hNZ := (toricRealVertexMap_mem_other_range_iff i j _).mp hR m hRemoved
            simp only [zpow_negSucc]
            exact (hFun.pow (t + 1)).inv (pow_ne_zero _ hNZ)
      have hProd (s : Finset (Fin 3)) (hs : s ⊆ Finset.univ.erase k) :
          ContDiffAt ℝ ∞ (fun u => ∏ m ∈ s, realRayDivisorCoordinateInclusion k u m ^
            chartCoordinates i (dualCharacter j l) m) w := by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.prod_empty]; exact contDiffAt_const
        | @insert m s hm hInd =>
            simp only [Finset.prod_insert hm]
            exact (hEach m (hs (Finset.mem_insert_self _ _))).mul (hInd (fun x hx => hs (Finset.mem_insert_of_mem hx)))
      exact hProd _ (Finset.Subset.rfl)
    have hWeight : ContDiffAt ℝ ∞ (fun u => A.weight b (C.symm u)) w := by
      have h := A.smooth a b
      rw [toricRealRayDivisorChart_target, contDiffOn_univ] at h
      exact h.contDiffAt
    exact hWeight.mul (hTransition.pow 2)
  · have hOut : p ∉ tsupport (A.weight b) := fun h => hb (A.support b h)
    have hNear : ∀ᶠ u in 𝓝 w, C.symm u ∉ tsupport (A.weight b) :=
      hC.continuousAt.eventually ((isClosed_tsupport (A.weight b)).isOpen_compl.eventually_mem hOut)
    have hEq : (fun u => A.weight b (C.symm u) * toricRealRayTransition i j k l (C.symm u) ^ 2)
        =ᶠ[𝓝 w] (fun _ => (0 : ℝ)) := by
      filter_upwards [hNear] with u hu
      have hZero : A.weight b (C.symm u) = 0 := by
        by_contra hn
        exact hu (subset_tsupport (f := A.weight b) hn)
      rw [hZero, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hEq

end

end Uniruledness.AbelianCover
