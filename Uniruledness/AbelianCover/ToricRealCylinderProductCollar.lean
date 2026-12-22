import Uniruledness.AbelianCover.ToricRealCylinderResolvedBoundarySmooth

/-!
# Product collar coordinates for the smooth toric filling
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology TopologicalSpace Uniruledness.AppendixA
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev X := ToricRealCylinder
private abbrev W := ToricRealCylinderResolved
private abbrev R := ↥toricRealPoints
private abbrev C := ↥toricRealCylinderPositiveRegion
private abbrev H := EuclideanHalfSpace 4
private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev U := Fin 3 → ℝ
private abbrev H1 := EuclideanHalfSpace 1
private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev V := U × E1
private abbrev I := 𝓡∂ 4
private abbrev J := 𝓘(ℝ, U)
private abbrev K := J.prod (𝓡∂ 1)

local instance toricProductCollarCylinderCharts : ChartedSpace H X := toricRealCylinderChartedSpace
local instance toricProductCollarCylinderManifold : IsManifold I ∞ X := toricRealCylinder_isManifold
local instance toricProductCollarWCharts : ChartedSpace H W := toricRealCylinderResolvedChartedSpace
local instance toricProductCollarWManifold : IsManifold I ∞ W := toricRealCylinderResolved_isManifold
local instance toricProductCollarRCharts : ChartedSpace U R := toricFixedRealChartedSpace
local instance toricProductCollarRManifold : IsManifold J ∞ R := toricFixedRealPoints_isManifold

/-- The nonnegative inward time coordinate of the collar, with the outer
bound of the chosen positive sheet omitted. -/
def toricRealCylinderCollarTime : Opens H1 :=
  ⟨{s | s.val 0 < 1 / 2}, isOpen_lt
    ((continuous_apply 0).comp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).continuous.comp continuous_subtype_val))
    continuous_const⟩

private abbrev T := ↥toricRealCylinderCollarTime
private abbrev P := R × T

private def oneVector (s : ℝ) : E1 := WithLp.toLp 2 (fun _ => s)

private theorem oneVector_contDiff : ContDiff ℝ ∞ oneVector := by
  have h : ContDiff ℝ ∞ (fun s : ℝ => (fun _ : Fin 1 => s)) := contDiff_pi.mpr (fun _ => contDiff_id)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).symm.contDiff.comp h

private theorem oneCoordinate_contDiff : ContDiff ℝ ∞ (fun v : E1 => v 0) :=
  (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ).contDiff.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).contDiff

/-- Map from real toric point and ordinary positive inward time to the
positive cylinder sheet. -/
def toricRealCylinderProductCollarMap (p : P) : C := by
  have hs : p.2.val.val 0 < (1 / 2 : ℝ) := p.2.property
  have h0 : 0 ≤ p.2.val.val 0 := p.2.val.property
  exact ⟨(p.1, ⟨1 - p.2.val.val 0, ⟨by linarith, by linarith⟩⟩), by
    change (1 / 2 : ℝ) < 1 - p.2.val.val 0
    linarith⟩

/-- The inverse product coordinates are ordinary toric projection and
inward time measured from the endpoint one. -/
def toricRealCylinderProductCollarInverse (x : C) : P := by
  have hx : (1 / 2 : ℝ) < x.val.2.val := x.property
  exact (x.val.1, ⟨⟨oneVector (1 - x.val.2.val), by
    change 0 ≤ 1 - x.val.2.val
    linarith [x.val.2.property.2]⟩, by
    change 1 - x.val.2.val < 1 / 2
    linarith⟩)

theorem toricRealCylinderProductCollar_left_inv :
    Function.LeftInverse toricRealCylinderProductCollarInverse toricRealCylinderProductCollarMap := by
  intro p
  apply Prod.ext
  · rfl
  apply Subtype.ext
  apply Subtype.ext
  ext j
  have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  change 1 - (1 - p.2.val.val 0) = p.2.val.val 0
  ring

theorem toricRealCylinderProductCollar_right_inv :
    Function.RightInverse toricRealCylinderProductCollarInverse toricRealCylinderProductCollarMap := by
  intro x
  apply Subtype.ext
  apply Prod.ext
  · rfl
  apply Subtype.ext
  change 1 - (1 - x.val.2.val) = x.val.2.val
  ring

private theorem collarMap_continuous : Continuous toricRealCylinderProductCollarMap := by
  have hTime : Continuous (fun p : P => 1 - p.2.val.val 0) := continuous_const.sub
    (oneCoordinate_contDiff.continuous.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd)))
  exact (continuous_fst.prodMk (hTime.subtype_mk _)).subtype_mk _

set_option maxHeartbeats 12000000 in
/-- The product collar map is smooth all the way to time zero. -/
theorem toricRealCylinderProductCollarMap_contMDiff :
    ContMDiff K I ∞ toricRealCylinderProductCollarMap := by
  apply (ContMDiff.subtypeVal_comp_iff toricRealCylinderPositiveRegion toricRealCylinderProductCollarMap).mp
  intro p
  let g (q : P) : X := (toricRealCylinderProductCollarMap q).val
  let d := chartAt U p.1
  obtain ⟨i, hi⟩ := chart_mem_atlas U p.1
  have hd : d = toricRealVertexChart i := hi.symm
  let e := toricRealCylinderHalfChart i true
  let c := chartAt (ModelProd U H1) p
  have hp : p ∈ c.source := mem_chart_source _ _
  have hE : g p ∈ e.source := by
    apply (toricRealCylinderHalfChart_source_iff i true (g p)).mpr
    refine ⟨hd ▸ mem_chart_source U p.1, ?_⟩
    have ht : p.2.val.val 0 < (1 / 2 : ℝ) := p.2.property
    change 1 - ((1 - p.2.val.val 0 + 1) / 2) < 1
    linarith
  have hea : e ∈ IsManifold.maximalAtlas I ∞ X :=
    (contDiffGroupoid ∞ I).subset_maximalAtlas ⟨(i, true), rfl⟩
  apply (contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hea hp hE).mpr
  refine ⟨(continuous_subtype_val.comp collarMap_continuous).continuousAt, ?_⟩
  let w := K (c p)
  let F (v : V) := incidenceHalfSpaceAmbient true (1 - v.2 0 / 2, v.1)
  have hT : ContDiff ℝ ∞ (fun v : V => 1 - v.2 0 / 2) :=
    contDiff_const.sub ((oneCoordinate_contDiff.comp contDiff_snd).div_const _)
  have hF : ContDiff ℝ ∞ F :=
    (incidenceHalfSpaceAmbient_contDiff true).comp (hT.prodMk contDiff_fst)
  have hw : w ∈ range K := mem_range_self _
  have hwT : K.symm w ∈ c.target := by rw [K.left_inv]; exact c.map_source hp
  have hEq (v : V) (hR : v ∈ range K) (hv : K.symm v ∈ c.target) :
      (↑(e.extend I) ∘ g ∘ ↑(c.extend K).symm) v = F v := by
    let q := c.symm (K.symm v)
    have hBack : K (c q) = v := by
      change K (c (c.symm (K.symm v))) = v
      rw [c.right_inv hv, K.right_inv hR]
    have hCoords : K (c q) = (d q.1, q.2.val.val) := rfl
    have h1 : d q.1 = v.1 := congrArg Prod.fst (hCoords.symm.trans hBack)
    have h2 : q.2.val.val 0 = v.2 0 := congrArg (fun z : V => z.2 0) (hCoords.symm.trans hBack)
    change I (e (g q)) = F v
    rw [cylinderHalfChart_coords]
    have hTime : cylinderTime (g q) = 1 - v.2 0 / 2 := by
      change (1 - q.2.val.val 0 + 1) / 2 = 1 - v.2 0 / 2
      rw [h2]
      ring
    have hToric : toricRealVertexChart i (g q).1 = v.1 := by
      change toricRealVertexChart i q.1 = v.1
      rw [← hd, h1]
    rw [hTime, hToric]
  have hNear : ∀ᶠ v in 𝓝[range K] w, K.symm v ∈ c.target :=
    K.continuousOn_symm w hw (c.open_target.mem_nhds hwT)
  have hGerm : (↑(e.extend I) ∘ g ∘ ↑(c.extend K).symm) =ᶠ[𝓝[range K] w] F := by
    filter_upwards [self_mem_nhdsWithin, hNear] with v hv hT
    exact hEq v hv hT
  exact hF.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq hGerm (hEq w hw hwT)


private theorem collarInverse_continuous : Continuous toricRealCylinderProductCollarInverse := by
  have hTime : Continuous (fun x : C => 1 - x.val.2.val) :=
    continuous_const.sub (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  exact (continuous_fst.comp continuous_subtype_val).prodMk
    ((oneVector_contDiff.continuous.comp hTime).subtype_mk _ |>.subtype_mk _)

set_option maxHeartbeats 12000000 in
/-- The inverse ordinary toric and inward-time coordinates are smooth on
the positive cylinder, including its boundary face. -/
theorem toricRealCylinderProductCollarInverse_contMDiff :
    ContMDiff I K ∞ toricRealCylinderProductCollarInverse := by
  intro x
  let g := toricRealCylinderProductCollarInverse
  let e := chartAt H x.val
  obtain ⟨⟨i, a⟩, he⟩ := chart_mem_atlas H x.val
  have he' : e = toricRealCylinderHalfChart i a := he.symm
  let c := chartAt H x
  let p := g x
  let d := chartAt (ModelProd U H1) p
  let dR := chartAt U p.1
  obtain ⟨j, hj⟩ := chart_mem_atlas U p.1
  have hj' : dR = toricRealVertexChart j := hj.symm
  have hx : x ∈ c.source := mem_chart_source H x
  have hp : p ∈ d.source := mem_chart_source _ _
  apply (contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
    (IsManifold.chart_mem_maximalAtlas p) hx hp).mpr
  refine ⟨collarInverse_continuous.continuousAt, ?_⟩
  let w := I (c x)
  let A := incidenceHalfSpaceAmbientInv a
  let F (v : E) : V := (toricRealVertexChart j (toricRealVertexMap i (A v).2), oneVector (2 - 2 * (A v).1))
  have hw : w ∈ range I := mem_range_self _
  have hwT : I.symm w ∈ c.target := by rw [I.left_inv]; exact c.map_source hx
  have hCoords (v : E) (hR : v ∈ range I) (hT : I.symm v ∈ c.target) :
      let q := c.symm (I.symm v)
      (cylinderTime q.val, toricRealVertexChart i q.val.1) = A v ∧
      toricRealVertexMap i (A v).2 = q.val.1 := by
    let q := c.symm (I.symm v)
    have hT' : I.symm v ∈ (e.subtypeRestr (s := toricRealCylinderPositiveRegion) ⟨x⟩).target := by
      rw [← Opens.chartAt_eq]
      exact hT
    have hET : I.symm v ∈ e.target := e.subtypeRestr_target_subset ⟨x⟩ hT'
    have hBack : q.val = e.symm (I.symm v) := e.subtypeRestr_symm_apply ⟨x⟩ hT'
    have hE' : I.symm v ∈ (toricRealCylinderHalfChart i a).target := he' ▸ hET
    have hV : (cylinderTime q.val, toricRealVertexChart i q.val.1) = A v := by
      rw [hBack, he']
      exact cylinderHalfChart_inverse_coords i a v hR hE'
    have hS : q.val ∈ e.source := hBack.symm ▸ e.map_target hET
    have hS' : q.val ∈ (toricRealCylinderHalfChart i a).source := he' ▸ hS
    refine ⟨hV, ?_⟩
    rw [← congrArg Prod.snd hV]
    exact (toricRealVertexChart i).left_inv ((toricRealCylinderHalfChart_source_iff i a q.val).mp hS').1
  have hBack : c.symm (I.symm w) = x := by rw [I.left_inv, c.left_inv hx]
  have hP0 : toricRealVertexMap i (A w).2 = x.val.1 := by
    have h := (hCoords w hw hwT).2
    rw [hBack] at h
    exact h
  have hJ : p.1 ∈ (toricRealVertexChart j).source := hj' ▸ mem_chart_source U p.1
  have hJ' : toricRealVertexMap i (A w).2 ∈ (toricRealVertexChart j).source := hP0.symm ▸ hJ
  have hA : ContDiff ℝ ∞ A := incidenceHalfSpaceAmbientInv_contDiff a
  let B (u : U) := toricRealVertexChart j (toricRealVertexMap i u)
  have hB : ContDiffAt ℝ ∞ B (A w).2 := toricRealVertexChart_transition_contDiffAt i j (A w).2 hJ'
  have hS : ContDiffAt ℝ ∞ (B ∘ fun v : E => (A v).2) w :=
    hB.comp w (contDiff_snd.comp hA).contDiffAt
  have hT : ContDiff ℝ ∞ (fun v : E => oneVector (2 - 2 * (A v).1)) :=
    oneVector_contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_fst.comp hA)))
  have hF : ContDiffAt ℝ ∞ F w := hS.prodMk hT.contDiffAt
  have hEq (v : E) (hR : v ∈ range I) (hT : I.symm v ∈ c.target) :
      (↑(d.extend K) ∘ g ∘ ↑(c.extend I).symm) v = F v := by
    let q := c.symm (I.symm v)
    have hV := (hCoords v hR hT).1
    have hP := (hCoords v hR hT).2
    change K (d (g q)) = F v
    have hK : K (d (g q)) = (dR q.val.1, oneVector (1 - q.val.2.val)) := rfl
    have hTime : 1 - q.val.2.val = 2 - 2 * (A v).1 := by
      have ht : (q.val.2.val + 1) / 2 = (A v).1 := congrArg Prod.fst hV
      linarith
    rw [hK, hj', hTime]
    change (toricRealVertexChart j q.val.1, oneVector (2 - 2 * (A v).1)) =
      (toricRealVertexChart j (toricRealVertexMap i (A v).2), oneVector (2 - 2 * (A v).1))
    rw [show toricRealVertexMap i (A v).2 = q.val.1 from hP]
  have hNear : ∀ᶠ v in 𝓝[range I] w, I.symm v ∈ c.target :=
    I.continuousOn_symm w hw (c.open_target.mem_nhds hwT)
  have hGerm : (↑(d.extend K) ∘ g ∘ ↑(c.extend I).symm) =ᶠ[𝓝[range I] w] F := by
    filter_upwards [self_mem_nhdsWithin, hNear] with v hv hT
    exact hEq v hv hT
  exact hF.contDiffWithinAt.congr_of_eventuallyEq hGerm (hEq w hw hwT)

/-- The positive cylinder sheet is the ordinary smooth product collar
of the real toric threefold. -/
def toricRealCylinderProductCollarDiffeomorph : P ≃ₘ^∞⟮K, I⟯ C where
  toFun := toricRealCylinderProductCollarMap
  invFun := toricRealCylinderProductCollarInverse
  left_inv := toricRealCylinderProductCollar_left_inv
  right_inv := toricRealCylinderProductCollar_right_inv
  contMDiff_toFun := toricRealCylinderProductCollarMap_contMDiff
  contMDiff_invFun := toricRealCylinderProductCollarInverse_contMDiff

/-- The resolved compact four-manifold has a genuine smooth open collar
of its entire boundary, in ordinary inward half-line time. -/
def toricRealCylinderResolvedProductCollar :
    P ≃ₘ^∞⟮K, I⟯ toricRealCylinderResolvedCollarRegion :=
  toricRealCylinderProductCollarDiffeomorph.trans toricRealCylinderResolvedCollarDiffeomorph

/-- Its zero time section equals the actual boundary identification. -/
theorem toricRealCylinderResolvedProductCollar_zero (y : R) :
    (toricRealCylinderResolvedProductCollar
      (y, ⟨0, by change (0 : ℝ) < 1 / 2; norm_num⟩)).val =
      (toricRealCylinderResolvedBoundaryDiffeomorph y).val := by
  change toricRealCylinderPositiveResolvedMap (toricRealCylinderProductCollarMap _) =
    toricRealCylinderPositiveResolvedMap (toricRealCylinderPositiveEndpoint y)
  congr 1
  apply Subtype.ext
  apply Prod.ext
  · rfl
  apply Subtype.ext
  change 1 - (0 : ℝ) = 1
  ring

end

end Uniruledness.AbelianCover
