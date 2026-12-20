import Uniruledness.AbelianCover.ToricRealCylinderInvolution
import Uniruledness.AbelianCover.IncidenceIntervalHalfSpace
import Uniruledness.AbelianCover.RealIncidenceBaseChartTransitions
import Uniruledness.AbelianCover.HalfSpaceBoundaryAtlas

/-!
# Standard half-space atlas of the compact real toric cylinder
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology Uniruledness.AppendixA
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev X := ToricRealCylinder
private abbrev R := ↥toricRealPoints
private abbrev U := Fin 3 → ℝ
private abbrev T := ↥(Set.Icc (-1 : ℝ) 1)
private abbrev T0 := ↥(Set.Icc (0 : ℝ) 1)
private abbrev H := EuclideanHalfSpace 4
private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev I := 𝓡∂ 4

/-- The affine identification of the symmetric cylinder parameter interval
with the ordinary closed unit interval. -/
def toricRealCylinderTimeHomeomorph : T ≃ₜ T0 where
  toFun := fun t => ⟨(t.val + 1) / 2, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩
  invFun := fun u => ⟨2 * u.val - 1, ⟨by linarith [u.property.1], by linarith [u.property.2]⟩⟩
  left_inv := fun t => Subtype.ext (by change 2 * ((t.val + 1) / 2) - 1 = t.val; ring)
  right_inv := fun u => Subtype.ext (by change ((2 * u.val - 1) + 1) / 2 = u.val; ring)
  continuous_toFun := ((continuous_subtype_val.add continuous_const).div_const _).subtype_mk _
  continuous_invFun := ((continuous_const.mul continuous_subtype_val).sub continuous_const).subtype_mk _

/-- The product chart of the cylinder with unit-interval time and ordinary real toric coordinates. -/
def toricRealCylinderProductChart (i : MaximalChart) : OpenPartialHomeomorph X (T0 × U) := by
  let c := toricRealVertexChart i
  let f (p : X) := (toricRealCylinderTimeHomeomorph p.2, c p.1)
  let g (u : T0 × U) : X := (toricRealVertexMap i u.2, toricRealCylinderTimeHomeomorph.symm u.1)
  let S : Set X := Prod.fst ⁻¹' c.source
  have hC : ContinuousOn (fun p : X => c p.1) S :=
    c.continuousOn.comp continuous_fst.continuousOn (fun _ hp => hp)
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
      open_source := c.open_source.preimage continuous_fst
      open_target := isOpen_univ
      continuousOn_toFun := (toricRealCylinderTimeHomeomorph.continuous.comp continuous_snd).continuousOn.prodMk hC
      continuousOn_invFun := ((hG.comp continuous_snd).prodMk
        (toricRealCylinderTimeHomeomorph.symm.continuous.comp continuous_fst)).continuousOn }
  · intro p hp
    exact Prod.ext (c.left_inv hp) (toricRealCylinderTimeHomeomorph.symm_apply_apply p.2)
  · intro u _
    exact Prod.ext (toricRealCylinderTimeHomeomorph.apply_symm_apply u.1) (c.right_inv (by simp [c]))

/-- The lower or upper standard half-space chart of the actual toric cylinder. -/
def toricRealCylinderHalfChart (i : MaximalChart) (upper : Bool) : OpenPartialHomeomorph X H :=
  (toricRealCylinderProductChart i).trans (incidenceIntervalHalfSpaceChart upper)

def cylinderTime (p : X) : ℝ := (toricRealCylinderTimeHomeomorph p.2).val

private theorem cylinderTime_mem (p : X) : cylinderTime p ∈ Icc (0 : ℝ) 1 :=
  (toricRealCylinderTimeHomeomorph p.2).property

/-- The actual half-space chart source condition is the toric vertex
chart together with omission of the opposite endpoint. -/
theorem toricRealCylinderHalfChart_source_iff (i : MaximalChart) (upper : Bool) (p : X) :
    p ∈ (toricRealCylinderHalfChart i upper).source ↔
      p.1 ∈ (toricRealVertexChart i).source ∧ incidenceParameterFlip upper (cylinderTime p) < 1 := Iff.rfl

theorem cylinderHalfChart_coords (i : MaximalChart) (upper : Bool) (p : X) :
    I (toricRealCylinderHalfChart i upper p) =
      incidenceHalfSpaceAmbient upper (cylinderTime p, toricRealVertexChart i p.1) := rfl

theorem cylinderHalfChart_inverse_coords (i : MaximalChart) (upper : Bool) (w : E)
    (hw : w ∈ range I) (ht : I.symm w ∈ (toricRealCylinderHalfChart i upper).target) :
    (cylinderTime ((toricRealCylinderHalfChart i upper).symm (I.symm w)),
      toricRealVertexChart i ((toricRealCylinderHalfChart i upper).symm (I.symm w)).1) =
        incidenceHalfSpaceAmbientInv upper w := by
  let y := I.symm w
  let j := incidenceIntervalHalfSpaceChart upper
  let u := j.symm y
  have hT : y ∈ j.target := ht.1
  have hEq := incidenceIntervalHalfSpaceChart_inverse_ambient upper y hT
  rw [show y.val = w from I.right_inv hw] at hEq
  change (cylinderTime ((toricRealCylinderProductChart i).symm u),
    toricRealVertexChart i ((toricRealCylinderProductChart i).symm u).1) = _
  have he : (cylinderTime ((toricRealCylinderProductChart i).symm u),
      toricRealVertexChart i ((toricRealCylinderProductChart i).symm u).1) = (u.1.val, u.2) :=
    Prod.ext (congrArg Subtype.val (toricRealCylinderTimeHomeomorph.apply_symm_apply u.1))
      ((toricRealVertexChart i).right_inv (by simp))
  exact he.trans hEq

set_option maxHeartbeats 7000000 in
/-- The ordinary real half-space transitions of the toric cylinder are smooth. -/
theorem toricRealCylinderHalfChart_transition_contDiffOn (i j : MaximalChart) (a b : Bool) :
    ContDiffOn ℝ ∞ (I ∘ (toricRealCylinderHalfChart i a).symm.trans
      (toricRealCylinderHalfChart j b) ∘ I.symm)
      (I.symm ⁻¹' ((toricRealCylinderHalfChart i a).symm.trans
        (toricRealCylinderHalfChart j b)).source ∩ range I) := by
  let c := toricRealCylinderHalfChart i a
  let d := toricRealCylinderHalfChart j b
  let S := I.symm ⁻¹' (c.symm.trans d).source ∩ range I
  let F (w : E) := incidenceHalfSpaceAmbient b ((incidenceHalfSpaceAmbientInv a w).1,
    toricRealVertexChart j (toricRealVertexMap i (incidenceHalfSpaceAmbientInv a w).2))
  have hEq (w : E) (hw : w ∈ S) : (I ∘ c.symm.trans d ∘ I.symm) w = F w := by
    let p := c.symm (I.symm w)
    have hp : p ∈ c.source := c.map_target hw.1.1
    have hCoord := cylinderHalfChart_inverse_coords i a w hw.2 hw.1.1
    have hBack : toricRealVertexMap i (toricRealVertexChart i p.1) = p.1 :=
      (toricRealVertexChart i).left_inv hp.1
    change I (d p) = _
    rw [cylinderHalfChart_coords]
    change incidenceHalfSpaceAmbient b (cylinderTime p, toricRealVertexChart j p.1) = F w
    change (cylinderTime p, toricRealVertexChart i p.1) = incidenceHalfSpaceAmbientInv a w at hCoord
    change _ = incidenceHalfSpaceAmbient b ((incidenceHalfSpaceAmbientInv a w).1,
      toricRealVertexChart j (toricRealVertexMap i (incidenceHalfSpaceAmbientInv a w).2))
    rw [← hCoord]
    change _ = incidenceHalfSpaceAmbient b (cylinderTime p,
      toricRealVertexChart j (toricRealVertexMap i (toricRealVertexChart i p.1)))
    rw [hBack]
  intro w hw
  have hwS : w ∈ S := hw
  let p := c.symm (I.symm w)
  have hp : p ∈ c.source := c.map_target hwS.1.1
  have hCoord := cylinderHalfChart_inverse_coords i a w hwS.2 hwS.1.1
  have hpJ : p.1 ∈ (toricRealVertexChart j).source := hwS.1.2.1
  have hY : toricRealVertexMap i (incidenceHalfSpaceAmbientInv a w).2 ∈ (toricRealVertexChart j).source := by
    rw [← hCoord]
    change toricRealVertexMap i (toricRealVertexChart i p.1) ∈ _
    have hBack : toricRealVertexMap i (toricRealVertexChart i p.1) = p.1 :=
      (toricRealVertexChart i).left_inv hp.1
    rw [hBack]
    exact hpJ
  have hT := toricRealVertexChart_transition_contDiffAt i j (incidenceHalfSpaceAmbientInv a w).2 hY
  have h₁ := (contDiff_fst.comp (incidenceHalfSpaceAmbientInv_contDiff a)).contDiffAt (x := w)
  have h₂ := (contDiff_snd.comp (incidenceHalfSpaceAmbientInv_contDiff a)).contDiffAt (x := w)
  have h₃ := hT.comp w h₂
  have hF := (incidenceHalfSpaceAmbient_contDiff b).contDiffAt.comp w (h₁.prodMk h₃)
  exact hF.contDiffWithinAt.congr (fun w' hw' => hEq w' hw') (hEq w hwS)

private theorem cylinderChart_cover (p : X) :
    ∃ (i : MaximalChart) (a : Bool), p ∈ (toricRealCylinderHalfChart i a).source := by
  let := toricFixedRealChartedSpace
  obtain ⟨i, hi⟩ := chart_mem_atlas U p.1
  have hY : p.1 ∈ (toricRealVertexChart i).source := hi.symm ▸ mem_chart_source U p.1
  by_cases ht : cylinderTime p < 1
  · exact ⟨i, false, (toricRealCylinderHalfChart_source_iff i false p).mpr ⟨hY, by simpa [incidenceParameterFlip] using ht⟩⟩
  · have ht' : cylinderTime p = 1 := le_antisymm (cylinderTime_mem p).2 (le_of_not_gt ht)
    exact ⟨i, true, (toricRealCylinderHalfChart_source_iff i true p).mpr ⟨hY, by simp [incidenceParameterFlip, ht']⟩⟩

set_option maxHeartbeats 3000000 in
/-- Standard half-space charts on the actual compact toric cylinder. -/
@[instance_reducible]
def toricRealCylinderChartedSpace : ChartedSpace H X where
  atlas := range (fun p : MaximalChart × Bool => toricRealCylinderHalfChart p.1 p.2)
  chartAt p := toricRealCylinderHalfChart (cylinderChart_cover p).choose (cylinderChart_cover p).choose_spec.choose
  mem_chart_source p := (cylinderChart_cover p).choose_spec.choose_spec
  chart_mem_atlas p := ⟨((cylinderChart_cover p).choose, (cylinderChart_cover p).choose_spec.choose), rfl⟩

/-- The actual compact real toric cylinder is a smooth four-manifold with boundary. -/
theorem toricRealCylinder_isManifold :
    letI := toricRealCylinderChartedSpace
    IsManifold I ∞ X := by
  let := toricRealCylinderChartedSpace
  apply isManifold_of_contDiffOn
  intro c d hc hd
  obtain ⟨⟨i, a⟩, rfl⟩ := hc
  obtain ⟨⟨j, b⟩, rfl⟩ := hd
  exact toricRealCylinderHalfChart_transition_contDiffOn i j a b

/-- The real cylinder has precisely its two ordinary endpoint faces as boundary. -/
theorem toricRealCylinder_isBoundaryPoint_iff (p : X) :
    letI := toricRealCylinderChartedSpace
    I.IsBoundaryPoint p ↔ p.2.val = -1 ∨ p.2.val = 1 := by
  letI := toricRealCylinderChartedSpace
  letI := toricRealCylinder_isManifold
  let c := chartAt H p
  obtain ⟨⟨i, a⟩, hc⟩ := chart_mem_atlas H p
  have hp : p ∈ c.source := mem_chart_source H p
  have hRange : (c.extend I) p ∈ range I := ⟨c p, rfl⟩
  have hInt : (c.extend I) p ∈ interior (range I) ↔ (c.extend I) p ∈ interior (c.extend I).target :=
    ⟨c.mem_interior_extend_target (c.map_source hp), fun hz => c.interior_extend_target_subset_interior_range (I := I) hz⟩
  have hB : I.IsBoundaryPoint p ↔ (c.extend I) p ∈ frontier (range I) := by
    rw [I.isBoundaryPoint_iff_not_isInteriorPoint, I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas H p) hp, ← hInt]
    simpa only [not_not] using (mem_interior_iff_notMem_frontier hRange).not
  rw [hB]
  change (c.extend (𝓡∂ 4)) p ∈ frontier (range (𝓡∂ 4)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  have hc' : c = toricRealCylinderHalfChart i a := hc.symm
  have hp' : p ∈ (toricRealCylinderHalfChart i a).source := hc' ▸ hp
  rw [hc']
  change 0 = (incidenceHalfSpaceAmbient a (cylinderTime p, toricRealVertexChart i p.1)) 0 ↔ _
  rw [incidenceHalfSpaceAmbient, incidenceParameterLinearEquiv_first]
  have ht : cylinderTime p = (p.2.val + 1) / 2 := rfl
  have hS := hp'.2
  change incidenceParameterFlip a (cylinderTime p) < 1 at hS
  cases a
  · simp [incidenceParameterFlip, ht] at hS ⊢
    constructor
    · intro he
      exact Or.inl (by linarith)
    · rintro (he | he) <;> linarith
  · simp [incidenceParameterFlip, ht] at hS ⊢
    constructor
    · intro he
      exact Or.inr (by linarith)
    · rintro (he | he) <;> linarith

private theorem cylinderTime_sign (p : X) :
    cylinderTime (toricRealCylinderSign p) = 1 - cylinderTime p := by
  change ((-p.2.val + 1) / 2 : ℝ) = 1 - (p.2.val + 1) / 2
  ring

private theorem signHalfChart_source (i : MaximalChart) (a : Bool) (p : X)
    (hp : p ∈ (toricRealCylinderHalfChart i a).source) :
    toricRealCylinderSign p ∈ (toricRealCylinderHalfChart i (!a)).source := by
  obtain ⟨hY, hT⟩ := (toricRealCylinderHalfChart_source_iff i a p).mp hp
  have hY' : toricRealSignInvolution p.1 ∈ (toricRealVertexChart i).source := by
    have h : toricRealVertexMap i (toricRealVertexChart i p.1) = p.1 :=
      (toricRealVertexChart i).left_inv hY
    rw [← h, toricRealSignInvolution_vertexMap]
    exact (toricRealVertexChart i).map_target (by simp)
  refine (toricRealCylinderHalfChart_source_iff i (!a) (toricRealCylinderSign p)).mpr ⟨hY', ?_⟩
  rw [cylinderTime_sign]
  cases a <;> simp [incidenceParameterFlip] at hT ⊢ <;> linarith

private theorem cylinderSign_vertexCoords (i : MaximalChart) (p : X)
    (hp : p.1 ∈ (toricRealVertexChart i).source) :
    toricRealVertexChart i (toricRealCylinderSign p).1 =
      toricRealVertexSignMap i (toricRealVertexChart i p.1) := by
  have h : toricRealVertexMap i (toricRealVertexChart i p.1) = p.1 := (toricRealVertexChart i).left_inv hp
  change toricRealVertexChart i (toricRealSignInvolution p.1) = _
  have hEq : toricRealSignInvolution p.1 = toricRealVertexMap i (toricRealVertexSignMap i (toricRealVertexChart i p.1)) :=
    (congrArg toricRealSignInvolution h.symm).trans (toricRealSignInvolution_vertexMap i _)
  rw [hEq]
  exact (toricRealVertexChart i).right_inv (by simp)

private theorem cylinderSign_vertexMap_contDiff (i : MaximalChart) :
    ContDiff ℝ ∞ (toricRealVertexSignMap i) := by
  apply contDiff_pi.mpr
  intro k
  change ContDiff ℝ ∞ (fun z : U => (-1 : ℝ) ^ toricVertexSignExponent i k * z k)
  exact contDiff_const.mul ((ContinuousLinearMap.proj k : U →L[ℝ] ℝ).contDiff)

set_option maxHeartbeats 8500000 in
/-- The simultaneous sign action and interval reversal is a smooth involution
of the actual compact toric cylinder, including at both boundary faces. -/
theorem toricRealCylinderSign_contMDiff :
    letI := toricRealCylinderChartedSpace
    ContMDiff I I ∞ toricRealCylinderSign := by
  letI := toricRealCylinderChartedSpace
  letI := toricRealCylinder_isManifold
  intro p
  obtain ⟨i, a, hp⟩ := cylinderChart_cover p
  let c := toricRealCylinderHalfChart i a
  let d := toricRealCylinderHalfChart i (!a)
  have hC : c ∈ IsManifold.maximalAtlas I ∞ X :=
    (contDiffGroupoid ∞ I).subset_maximalAtlas ⟨(i, a), rfl⟩
  have hD : d ∈ IsManifold.maximalAtlas I ∞ X :=
    (contDiffGroupoid ∞ I).subset_maximalAtlas ⟨(i, !a), rfl⟩
  have hSign : toricRealCylinderSign p ∈ d.source := signHalfChart_source i a p hp
  apply (contMDiffAt_iff_of_mem_maximalAtlas hC hD hp hSign).mpr
  refine ⟨toricRealCylinderSign_continuous.continuousAt, ?_⟩
  let w := I (c p)
  have hw : w ∈ range I := mem_range_self _
  have ht : I.symm w ∈ c.target := by rw [I.left_inv]; exact c.map_source hp
  let F (v : E) := incidenceHalfSpaceAmbient (!a) (1 - (incidenceHalfSpaceAmbientInv a v).1,
    toricRealVertexSignMap i (incidenceHalfSpaceAmbientInv a v).2)
  have h₁ : ContDiff ℝ ∞ (fun v : E => 1 - (incidenceHalfSpaceAmbientInv a v).1) :=
    contDiff_const.sub (contDiff_fst.comp (incidenceHalfSpaceAmbientInv_contDiff a))
  have h₂ : ContDiff ℝ ∞ (fun v : E => toricRealVertexSignMap i (incidenceHalfSpaceAmbientInv a v).2) :=
    (cylinderSign_vertexMap_contDiff i).comp (contDiff_snd.comp (incidenceHalfSpaceAmbientInv_contDiff a))
  have hF : ContDiff ℝ ∞ F := (incidenceHalfSpaceAmbient_contDiff (!a)).comp (h₁.prodMk h₂)
  have hEq (v : E) (hv : v ∈ range I) (hV : I.symm v ∈ c.target) :
      (I ∘ d ∘ toricRealCylinderSign ∘ c.symm ∘ I.symm) v = F v := by
    let q := c.symm (I.symm v)
    have hq : q ∈ c.source := c.map_target hV
    have hCoord := cylinderHalfChart_inverse_coords i a v hv hV
    change (cylinderTime q, toricRealVertexChart i q.1) = incidenceHalfSpaceAmbientInv a v at hCoord
    change I (d (toricRealCylinderSign q)) = _
    rw [cylinderHalfChart_coords, cylinderTime_sign, cylinderSign_vertexCoords i q hq.1]
    change _ = incidenceHalfSpaceAmbient (!a) (1 - (incidenceHalfSpaceAmbientInv a v).1,
      toricRealVertexSignMap i (incidenceHalfSpaceAmbientInv a v).2)
    rw [← hCoord]
  have hNear : I.symm ⁻¹' c.target ∈ 𝓝[range I] w :=
    I.continuousOn_symm w hw (c.open_target.mem_nhds ht)
  have hGerm : (I ∘ d ∘ toricRealCylinderSign ∘ c.symm ∘ I.symm) =ᶠ[𝓝[range I] w] F := by
    filter_upwards [hNear, self_mem_nhdsWithin] with v hv hR
    exact hEq v hR hv
  exact hF.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq hGerm (hEq w hw ht)

end

end Uniruledness.AbelianCover
