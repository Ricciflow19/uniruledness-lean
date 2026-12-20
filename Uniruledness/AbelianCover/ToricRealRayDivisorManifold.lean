import Uniruledness.AbelianCover.ToricRealRayProductChart

/-!
# The smooth compact real toric ray divisor
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology Uniruledness.AppendixA
open scoped ContDiff Topology Manifold

noncomputable section

private abbrev U := Fin 3 → ℝ
private abbrev W := Fin 2 → ℝ
private abbrev R := ↥toricRealPoints
private abbrev D (r : Fin 6) := ↥(toricRealRayDivisor r)
private abbrev RayChart (r : Fin 6) := {p : MaximalChart × Fin 3 // chartFacet p.1 p.2 = r}

/-- Split the normal coordinate of a real affine chart from the other two coordinates. -/
def realRayCoordinateSplit (k : Fin 3) : U ≃L[ℝ] (ℝ × W) :=
  let e := Equiv.swap (0 : Fin 3) k
  (show U ≃ₗ[ℝ] (ℝ × W) from
    { toFun := fun z => (z k, fun j => z (e j.succ))
      invFun := fun x j => (Fin.cons x.1 x.2 : U) (e j)
      left_inv := fun z => by
        funext j
        let m := e j
        have hm : e m = j := Equiv.swap_apply_self _ _ _
        change (Fin.cons (z k) (fun b => z (e b.succ)) : U) m = z j
        rw [← hm]
        refine Fin.cases ?_ (fun _ => ?_) m
        · simp [e]
        · rfl
      right_inv := fun x => by
        apply Prod.ext
        · change (Fin.cons x.1 x.2 : U) (e k) = x.1
          simp [e]
        · funext j
          change (Fin.cons x.1 x.2 : U) (e (e j.succ)) = x.2 j
          rw [show e (e j.succ) = j.succ from Equiv.swap_apply_self _ _ _]
          rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

@[simp] theorem realRayCoordinateSplit_first (k : Fin 3) (z : U) : (realRayCoordinateSplit k z).1 = z k := rfl

/-- Inclusion of the real coordinate hyperplane in a ray vertex chart. -/
def realRayDivisorCoordinateInclusion (k : Fin 3) (z : W) : U :=
  (realRayCoordinateSplit k).symm (0, z)

theorem realRayDivisorCoordinateInclusion_zero (k : Fin 3) (z : W) :
    realRayDivisorCoordinateInclusion k z k = 0 := by
  rw [← realRayCoordinateSplit_first k (realRayDivisorCoordinateInclusion k z)]
  exact congrArg Prod.fst ((realRayCoordinateSplit k).apply_symm_apply (0, z))

private def realRayDivisorCoordinateProjection (k : Fin 3) (z : U) : W :=
  (realRayCoordinateSplit k z).2

private theorem divisorCoordinateInclusion_contDiff (k : Fin 3) :
    ContDiff ℝ ∞ (realRayDivisorCoordinateInclusion k) :=
  (realRayCoordinateSplit k).symm.contDiff.comp (contDiff_const.prodMk contDiff_id)

private theorem divisorCoordinateProjection_contDiff (k : Fin 3) :
    ContDiff ℝ ∞ (realRayDivisorCoordinateProjection k) :=
  contDiff_snd.comp (realRayCoordinateSplit k).contDiff

/-- The real coordinate divisor in every chart containing its ray has an
ordinary affine coordinate chart by vanishing of its normal coordinate. -/
def toricRealRayDivisorChart (r : Fin 6) (a : RayChart r) : OpenPartialHomeomorph (D r) W := by
  let i := a.val.1
  let k := a.val.2
  let c := toricRealVertexChart i
  let f (q : D r) := realRayDivisorCoordinateProjection k (c q.val)
  let g (z : W) : D r := ⟨toricRealVertexMap i (realRayDivisorCoordinateInclusion k z),
    (toricRealRayDivisor_vertex_iff r i _).mpr ⟨k, a.property, realRayDivisorCoordinateInclusion_zero k z⟩⟩
  let S : Set (D r) := Subtype.val ⁻¹' c.source
  have hZero (p : D r) (hp : p ∈ S) : c p.val k = 0 := by
    have he : toricRealVertexMap i (c p.val) = p.val := c.left_inv hp
    obtain ⟨l, hl, hz⟩ := (toricRealRayDivisor_vertex_iff r i _).mp (he.symm ▸ p.property)
    have hEq : l = k := chartFacet_injective i (hl.trans a.property.symm)
    exact hEq ▸ hz
  have hC : ContinuousOn (fun p : D r => c p.val) S :=
    c.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hp => hp)
  have hG : Continuous (toricRealVertexMap i) :=
    ((toricComplexVertexMap_openEmbedding i).continuous.comp realToricCoordinateInclusion.continuous).subtype_mk _
  refine
    { toFun := f
      invFun := g
      source := S
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun _ _ => c.map_target (by simp [c])
      left_inv' := ?_
      right_inv' := ?_
      open_source := c.open_source.preimage continuous_subtype_val
      open_target := isOpen_univ
      continuousOn_toFun := (divisorCoordinateProjection_contDiff k).continuous.comp_continuousOn hC
      continuousOn_invFun := (hG.comp (divisorCoordinateInclusion_contDiff k).continuous).subtype_mk _ |>.continuousOn }
  · intro p hp
    apply Subtype.ext
    change toricRealVertexMap i (realRayDivisorCoordinateInclusion k (realRayDivisorCoordinateProjection k (c p.val))) = p.val
    have h : realRayDivisorCoordinateInclusion k (realRayDivisorCoordinateProjection k (c p.val)) = c p.val := by
      apply (realRayCoordinateSplit k).injective
      change (realRayCoordinateSplit k) ((realRayCoordinateSplit k).symm (0, (realRayCoordinateSplit k (c p.val)).2)) = _
      rw [(realRayCoordinateSplit k).apply_symm_apply]
      exact Prod.ext (hZero p hp).symm rfl
    rw [h]
    exact c.left_inv hp
  · intro z _
    change realRayDivisorCoordinateProjection k (c (toricRealVertexMap i (realRayDivisorCoordinateInclusion k z))) = z
    have h : c (toricRealVertexMap i (realRayDivisorCoordinateInclusion k z)) = realRayDivisorCoordinateInclusion k z :=
      c.right_inv (by simp [c])
    rw [h]
    exact congrArg Prod.snd ((realRayCoordinateSplit k).apply_symm_apply (0, z))

@[simp] theorem toricRealRayDivisorChart_source (r : Fin 6) (a : RayChart r) :
    (toricRealRayDivisorChart r a).source = Subtype.val ⁻¹' (toricRealVertexChart a.val.1).source := rfl

@[simp] theorem toricRealRayDivisorChart_target (r : Fin 6) (a : RayChart r) :
    (toricRealRayDivisorChart r a).target = univ := rfl

private theorem toricRealRayDivisorChart_cover (r : Fin 6) (p : D r) :
    ∃ a : RayChart r, p ∈ (toricRealRayDivisorChart r a).source := by
  obtain ⟨i, k, z, hk, _, hq⟩ := p.property
  refine ⟨⟨(i, k), hk⟩, ?_⟩
  change p.val ∈ (toricRealVertexChart i).source
  rw [← hq]
  exact (toricRealVertexChart i).map_target (by simp)

/-- The actual real ray divisor has a two-dimensional atlas. -/
@[instance_reducible]
def toricRealRayDivisorChartedSpace (r : Fin 6) : ChartedSpace W (D r) where
  atlas := range (toricRealRayDivisorChart r)
  chartAt p := toricRealRayDivisorChart r (toricRealRayDivisorChart_cover r p).choose
  mem_chart_source p := (toricRealRayDivisorChart_cover r p).choose_spec
  chart_mem_atlas p := mem_range_self _

/-- The real toric ray divisor is a smooth two-manifold in its actual closed-subset topology. -/
theorem toricRealRayDivisor_isManifold (r : Fin 6) :
    letI := toricRealRayDivisorChartedSpace r
    IsManifold 𝓘(ℝ, W) ∞ (D r) := by
  let := toricRealRayDivisorChartedSpace r
  apply isManifold_of_contDiffOn
  intro c d hc hd
  obtain ⟨a, rfl⟩ := hc
  obtain ⟨b, rfl⟩ := hd
  intro z hz
  let I := realRayDivisorCoordinateInclusion a.val.2
  have hIn : toricRealVertexMap a.val.1 (I z) ∈ (toricRealVertexChart b.val.1).source := hz.1.2
  have hC := toricRealVertexChart_transition_contDiffAt a.val.1 b.val.1 (I z) hIn
  have hT := hC.comp z (divisorCoordinateInclusion_contDiff a.val.2).contDiffAt
  have hS := (divisorCoordinateProjection_contDiff b.val.2).contDiffAt.comp z hT
  exact hS.contDiffWithinAt

/-- Ordinary Euclidean coordinate changes of the real divisor charts are smooth on their open overlaps. -/
theorem toricRealRayDivisorChart_transition_contDiffAt (r : Fin 6) (a b : RayChart r) (z : W)
    (hz : (toricRealRayDivisorChart r a).symm z ∈ (toricRealRayDivisorChart r b).source) :
    ContDiffAt ℝ ∞ (fun w => toricRealRayDivisorChart r b ((toricRealRayDivisorChart r a).symm w)) z := by
  let I := realRayDivisorCoordinateInclusion a.val.2
  have hIn : toricRealVertexMap a.val.1 (I z) ∈ (toricRealVertexChart b.val.1).source := hz
  have hC := toricRealVertexChart_transition_contDiffAt a.val.1 b.val.1 (I z) hIn
  have hT := hC.comp z (divisorCoordinateInclusion_contDiff a.val.2).contDiffAt
  have hS := (divisorCoordinateProjection_contDiff b.val.2).contDiffAt.comp z hT
  exact hS

/-- The divisor chart is the projection to the two base coordinates
after splitting the normal coordinate. -/
theorem toricRealRayDivisorChart_apply (r : Fin 6) (a : RayChart r) (p : D r) :
    toricRealRayDivisorChart r a p =
      (realRayCoordinateSplit a.val.2 (toricRealVertexChart a.val.1 p.val)).2 := rfl

theorem toricRealRayDivisorChart_inverse_coe (r : Fin 6) (a : RayChart r) (z : W) :
    ((toricRealRayDivisorChart r a).symm z).val =
      toricRealVertexMap a.val.1 (realRayDivisorCoordinateInclusion a.val.2 z) := rfl

end

end Uniruledness.AbelianCover
