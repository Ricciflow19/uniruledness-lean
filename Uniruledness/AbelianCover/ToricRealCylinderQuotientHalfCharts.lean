import Uniruledness.AbelianCover.ToricRealCylinderRayCoordinates
import Uniruledness.AbelianCover.ToricRealCylinderAffineSmoothCoordinates
import Uniruledness.AbelianCover.FourDimensionalInteriorHalfSpaceChart
import Uniruledness.AbelianCover.InvolutionLocalFreeSheet
import Uniruledness.AbelianCover.ComplexSquareLocalInverse

/-!
# Standard half-space quotient charts of the toric cylinder away from the isolated orbit
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology TopologicalSpace Function Uniruledness.AppendixA
open scoped ContDiff Manifold Topology LinearAlgebra.Projectivization

noncomputable section

private abbrev X := ToricRealCylinder
private abbrev Q := ToricRealCylinderOrbit
private abbrev U := Fin 3 → ℝ
private abbrev W := Fin 2 → ℝ
private abbrev V := W × ℂ
private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev H := EuclideanHalfSpace 4
private abbrev I := 𝓡∂ 4
private abbrev J := 𝓘(ℝ, ℝ × U)
private abbrev J' := 𝓘(ℝ, V)
private abbrev RayChart (r : Fin 6) := {p : MaximalChart × Fin 3 // chartFacet p.1 p.2 = r}

local instance toricRealCylinderQuotientHalfChartsLocalInstance1 : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) := complexProjectivization_t2Space ToricHomogeneousIndex
local instance toricRealCylinderQuotientHalfChartsLocalInstance2 : ChartedSpace H X := toricRealCylinderChartedSpace
local instance toricRealCylinderQuotientHalfChartsLocalInstance3 : IsManifold I ∞ X := toricRealCylinder_isManifold

/-- An ordinary free local sheet of the smooth toric cylinder. -/
abbrev ToricRealCylinderFreeSheet := InvolutionLocalFreeSheet I toricRealCylinderSign

private abbrev FreeSheet := ToricRealCylinderFreeSheet

/-- The free-sheet quotient chart of the actual cylinder orbit space. -/
def toricRealCylinderFreeOrbitChart (A : FreeSheet) : OpenPartialHomeomorph Q H :=
  A.chart I toricRealCylinderSign toricRealCylinderSign_involutive toricRealCylinderSign_continuous

/-- The fixed-ray square quotient chart, written in the ordinary interior of
the four-dimensional half-space model. -/
def toricRealCylinderRayHalfChart {r : Fin 6} (A : ToricRealRayNormData r)
    (hr : r = 0 ∨ r = 5) (a : RayChart r) (x : toricRealCylinderRayDomain a) : OpenPartialHomeomorph Q H :=
  (toricRealCylinderRayOrbitChart A hr a x).trans fourInteriorHalfSpaceChart

theorem toricRealCylinderRayHalfChart_source {r : Fin 6} (A : ToricRealRayNormData r)
    (hr : r = 0 ∨ r = 5) (a : RayChart r) (x : toricRealCylinderRayDomain a) :
    (toricRealCylinderRayHalfChart A hr a x).source =
      toricRealCylinderOrbitProjection '' toricRealCylinderRayDomain a := by
  rw [toricRealCylinderRayHalfChart, OpenPartialHomeomorph.trans_source, fourInteriorHalfSpaceChart_source,
    preimage_univ, inter_univ, toricRealCylinderRayOrbitChart_source]

theorem toricRealCylinderRayHalfChart_model_apply {r : Fin 6} (A : ToricRealRayNormData r)
    (hr : r = 0 ∨ r = 5) (a : RayChart r) (x y : toricRealCylinderRayDomain a) :
    I (toricRealCylinderRayHalfChart A hr a x (toricRealCylinderOrbitProjection y.val)) =
      fourInteriorAmbient (toricRealCylinderRaySquareCoordinates A a y) := by
  change fourInteriorAmbient (toricRealCylinderRayOrbitChart A hr a x (toricRealCylinderOrbitProjection y.val)) = _
  rw [toricRealCylinderRayOrbitChart_apply]

private theorem rayDomain_of_orbitImage {r : Fin 6} (a : RayChart r) (p : X)
    (hp : toricRealCylinderOrbitProjection p ∈ toricRealCylinderOrbitProjection '' toricRealCylinderRayDomain a) :
    p ∈ toricRealCylinderRayDomain a := by
  obtain ⟨x, hx, he⟩ := hp
  rcases (involutionOrbitMap_eq_iff toricRealCylinderSign toricRealCylinderSign_involutive x p).mp he with h | h
  · exact h ▸ hx
  · exact h ▸ toricRealCylinderRayDomain_sign a ⟨x, hx⟩

private def squarePair (v : V) : V := (v.1, v.2 ^ 2)

private theorem squarePair_contDiff : ContDiff ℝ ∞ squarePair :=
  contDiff_fst.prodMk (contDiff_snd.pow 2)

set_option maxHeartbeats 11000000 in
/-- Changes from an arbitrary ordinary free-sheet quotient chart to a
fixed-ray square chart are smooth on their full overlap. -/
theorem toricRealCylinderFreeToRay_transition_contDiffOn (B : FreeSheet) {r : Fin 6}
    (A : ToricRealRayNormData r) (hr : r = 0 ∨ r = 5) (a : RayChart r) (x : toricRealCylinderRayDomain a) :
    ContDiffOn ℝ ∞ (I ∘ (toricRealCylinderFreeOrbitChart B).symm.trans
      (toricRealCylinderRayHalfChart A hr a x) ∘ I.symm)
      (I.symm ⁻¹' ((toricRealCylinderFreeOrbitChart B).symm.trans
        (toricRealCylinderRayHalfChart A hr a x)).source ∩ range I) := by
  let c := toricRealCylinderFreeOrbitChart B
  let d := toricRealCylinderRayHalfChart A hr a x
  let e := B.ambientChart
  let S := I.symm ⁻¹' (c.symm.trans d).source ∩ range I
  intro w hw
  have hwS : w ∈ S := hw
  let z := I.symm w
  let p := e.symm z
  obtain ⟨hzE, hpSheet, hP⟩ := B.chart_inverse I toricRealCylinderSign toricRealCylinderSign_involutive
    toricRealCylinderSign_continuous z hwS.1.1
  change c.symm z = toricRealCylinderOrbitProjection p at hP
  have hpE : p ∈ e.source := B.subset_chart hpSheet
  have hpD : p ∈ toricRealCylinderRayDomain a := by
    apply rayDomain_of_orbitImage a p
    rw [← hP, ← toricRealCylinderRayHalfChart_source A hr a x]
    exact hwS.1.2
  have hAt := toricRealCylinderAffineCoordinates_contMDiffAt a.val.1 p hpD.1
  have hAtlas : chartAt (ℝ × U) (toricRealCylinderAffineCoordinates a.val.1 p) ∈
      IsManifold.maximalAtlas J ∞ (ℝ × U) := IsManifold.chart_mem_maximalAtlas _
  have hDiff := ((contMDiffAt_iff_of_mem_maximalAtlas B.maximalAtlas hAtlas hpE
    (mem_chart_source _ _)).mp hAt).2
  have hCenter : e.extend I p = w := by
    change I (e (e.symm z)) = w
    rw [e.right_inv hzE]
    exact I.right_inv hwS.2
  rw [hCenter] at hDiff
  let G (v : E) := toricRealCylinderAffineCoordinates a.val.1 (e.symm (I.symm v))
  have hG : ContDiffWithinAt ℝ ∞ G (range I) w := hDiff
  let F := fourInteriorAmbient ∘ squarePair ∘ toricRealCylinderRayAffineCoordinates A a ∘ G
  have hF : ContDiffWithinAt ℝ ∞ F (range I) w :=
    ((fourInteriorAmbient_contDiff.comp squarePair_contDiff).comp
      (toricRealCylinderRayAffineCoordinates_contDiff A a)).comp_contDiffWithinAt hG
  have hNear : ∀ᶠ v in 𝓝 w, e.symm (I.symm v) ∈ toricRealCylinderRayDomain a :=
    ((e.symm.continuousAt hzE).comp I.continuous_symm.continuousAt).eventually
      ((toricRealCylinderRayDomain a).isOpen.eventually_mem hpD)
  have hEq (v : E) (hv : I.symm v ∈ c.target) (hD : e.symm (I.symm v) ∈ toricRealCylinderRayDomain a) :
      (I ∘ c.symm.trans d ∘ I.symm) v = F v := by
    let y : toricRealCylinderRayDomain a := ⟨e.symm (I.symm v), hD⟩
    have hQ := (B.chart_inverse I toricRealCylinderSign toricRealCylinderSign_involutive
      toricRealCylinderSign_continuous (I.symm v) hv).2.2
    change c.symm (I.symm v) = toricRealCylinderOrbitProjection y.val at hQ
    change I (toricRealCylinderRayHalfChart A hr a x (c.symm (I.symm v))) = _
    rw [hQ, toricRealCylinderRayHalfChart_model_apply A hr a x y]
    change fourInteriorAmbient (squarePair (toricRealCylinderRayRawCoordinates A a y)) = _
    rw [toricRealCylinderRayAffineCoordinates_eq]
    rfl
  have hGerm : (I ∘ c.symm.trans d ∘ I.symm) =ᶠ[𝓝[S] w] F := by
    filter_upwards [self_mem_nhdsWithin, hNear.filter_mono nhdsWithin_le_nhds] with v hv hD
    exact hEq v hv.1.1 hD
  exact (hF.mono inter_subset_right).congr_of_eventuallyEq hGerm (hEq w hwS.1.1 hpD)

private def rayPointFromRaw {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) (u : V) : X :=
  toricRealCylinderAffinePoint a.val.1 (toricRealCylinderRayAffineInverse A a u)

private theorem rayPointFromRaw_eq {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r)
    (u : toricRealCylinderRayRawTarget) :
    rayPointFromRaw A a u.val = ((toricRealCylinderRayRawHomeomorph A a).symm u).val := by
  let y := (toricRealCylinderRayRawHomeomorph A a).symm u
  have h := toricRealCylinderRayRawInverse_affineCoordinates A a u
  change toricRealCylinderAffineCoordinates a.val.1 y.val = toricRealCylinderRayAffineInverse A a u.val at h
  change toricRealCylinderAffinePoint a.val.1 (toricRealCylinderRayAffineInverse A a u.val) = _
  rw [← h, toricRealCylinderAffinePoint_inverse a.val.1 y.val y.property.1]

private theorem rayPointFromRaw_contMDiffAt {r : Fin 6} (A : ToricRealRayNormData r) (a : RayChart r) (u : V)
    (hu : u ∈ toricRealCylinderRayRawTarget) :
    ContMDiffAt J' I ∞ (rayPointFromRaw A a) u := by
  have hTime : (toricRealCylinderRayAffineInverse A a u).1 ∈ Ioo (-1 : ℝ) 1 := hu
  exact (toricRealCylinderAffinePoint_contMDiffAt a.val.1 _ hTime).comp u
    ((toricRealCylinderRayAffineInverse_contDiff A a).contDiffAt.contMDiffAt)

set_option maxHeartbeats 18000000 in
/-- Changes from the branched square coordinates to a free-sheet chart
are smooth on their overlap, by the local smooth square inverse at nonzero normals. -/
theorem toricRealCylinderRayToFree_transition_contDiffOn (B : FreeSheet) {r : Fin 6}
    (A : ToricRealRayNormData r) (hr : r = 0 ∨ r = 5) (a : RayChart r) (x : toricRealCylinderRayDomain a) :
    ContDiffOn ℝ ∞ (I ∘ (toricRealCylinderRayHalfChart A hr a x).symm.trans
      (toricRealCylinderFreeOrbitChart B) ∘ I.symm)
      (I.symm ⁻¹' ((toricRealCylinderRayHalfChart A hr a x).symm.trans
        (toricRealCylinderFreeOrbitChart B)).source ∩ range I) := by
  let c := toricRealCylinderRayHalfChart A hr a x
  let d := toricRealCylinderFreeOrbitChart B
  let e := B.ambientChart
  let S := I.symm ⁻¹' (c.symm.trans d).source ∩ range I
  intro w hw
  have hwS : w ∈ S := hw
  let z := I.symm w
  have hzT : z ∈ c.target := hwS.1.1
  have hzD : c.symm z ∈ d.source := hwS.1.2
  have hWpos : 0 < w 0 := by
    have h : z ∈ fourInteriorHalfSpaceChart.target := hzT.1
    change 0 < z.val 0 at h
    rwa [show z.val = w from I.right_inv hwS.2] at h
  let v := fourInteriorAmbientInverse w
  have hv : fourInteriorHalfSpaceChart.symm z = v := fourInteriorHalfSpaceChart_inverse_ambient w hwS.2
  have hDt : d (c.symm z) ∈ d.target := d.map_source hzD
  let p := e.symm (d (c.symm z))
  obtain ⟨_, hpSheet, hQ⟩ := B.chart_inverse I toricRealCylinderSign toricRealCylinderSign_involutive
    toricRealCylinderSign_continuous (d (c.symm z)) hDt
  change d.symm (d (c.symm z)) = toricRealCylinderOrbitProjection p at hQ
  have hOrbit : toricRealCylinderOrbitProjection p = c.symm z := hQ.symm.trans (d.left_inv hzD)
  have hpD : p ∈ toricRealCylinderRayDomain a := by
    apply rayDomain_of_orbitImage a p
    rw [hOrbit, ← toricRealCylinderRayHalfChart_source A hr a x]
    exact c.map_target hzT
  let y : toricRealCylinderRayDomain a := ⟨p, hpD⟩
  let u := toricRealCylinderRayRawCoordinates A a y
  have huStrip : u ∈ toricRealCylinderRayRawTarget := y.property.2
  have huSq : squarePair u = v := by
    have hApply : c (toricRealCylinderOrbitProjection p) = fourInteriorHalfSpaceChart (squarePair u) := by
      change fourInteriorHalfSpaceChart
        (toricRealCylinderRayOrbitChart A hr a x (toricRealCylinderOrbitProjection y.val)) = _
      rw [toricRealCylinderRayOrbitChart_apply A hr a x y]
      rfl
    have hEq : fourInteriorHalfSpaceChart (squarePair u) = z :=
      hApply.symm.trans (hOrbit.symm ▸ c.right_inv hzT)
    exact ((fourInteriorHalfSpaceChart.left_inv (mem_univ (squarePair u))).symm.trans
      (congrArg fourInteriorHalfSpaceChart.symm hEq)).trans hv
  have huNZ : u.2 ≠ 0 := by
    intro h
    have hFix := toricRealCylinderRayRawCoordinates_zero_normal_fixed A hr a y h
    change toricRealCylinderSign p = p at hFix
    have hSheet : p ∈ B.domain := hpSheet
    have hPre : p ∈ toricRealCylinderSign ⁻¹' (B.domain : Set X) := by
      change toricRealCylinderSign p ∈ B.domain
      rw [hFix]
      exact hSheet
    exact (Set.disjoint_left.mp B.disjoint hSheet hPre).elim
  obtain ⟨l, hl, hlEq, _, hlInv⟩ := complexSquare_exists_openLocalDiffeomorph u.2 huNZ
  have hLv : l u.2 = v.2 := by
    rw [hlEq]
    exact congrArg Prod.snd huSq
  have hLT : v.2 ∈ l.target := hLv ▸ l.map_source hl
  let root (k : V) : V := (k.1, l.symm k.2)
  have hRoot : root v = u := by
    apply Prod.ext
    · exact (congrArg Prod.fst huSq).symm
    · change l.symm v.2 = u.2
      rw [← hLv, l.left_inv hl]
  have hRootSmooth : ContDiffAt ℝ ∞ root v :=
    contDiff_fst.contDiffAt.prodMk
      ((hlInv.contDiffAt (l.open_target.mem_nhds hLT)).comp v contDiff_snd.contDiffAt)
  let point (k : V) := rayPointFromRaw A a (root k)
  have hRootStrip : root v ∈ toricRealCylinderRayRawTarget := hRoot.symm ▸ huStrip
  have hPointSmooth : ContMDiffAt J' I ∞ point v :=
    (rayPointFromRaw_contMDiffAt A a _ hRootStrip).comp v hRootSmooth.contMDiffAt
  have hPoint : point v = p := by
    change rayPointFromRaw A a (root v) = p
    rw [hRoot]
    have h := rayPointFromRaw_eq A a ⟨u, huStrip⟩
    change rayPointFromRaw A a u = _ at h
    have hInv : (toricRealCylinderRayRawHomeomorph A a).symm ⟨u, huStrip⟩ = y :=
      (toricRealCylinderRayRawHomeomorph A a).symm_apply_apply y
    rw [hInv] at h
    exact h
  have hpE : point v ∈ e.source := hPoint.symm ▸ B.subset_chart hpSheet
  have hSmooth := ((contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas v) B.maximalAtlas
    (mem_chart_source V v) hpE).mp hPointSmooth).2
  have hOut : ContDiffAt ℝ ∞ (fun k => I (e (point k))) v := by
    apply contDiffWithinAt_univ.mp
    change ContDiffWithinAt ℝ ∞ (fun k => I (e (point k))) (range J') v at hSmooth
    rwa [show range J' = univ by simp] at hSmooth
  have hInvSmooth := fourInteriorAmbientInverse_contDiffAt w hWpos
  let F (w' : E) := I (e (point (fourInteriorAmbientInverse w')))
  have hF : ContDiffAt ℝ ∞ F w := by
    have h := hOut.comp w hInvSmooth
    exact h
  have hCRoot : ContinuousAt (fun w' => root (fourInteriorAmbientInverse w')) w :=
    ContinuousAt.comp (f := fourInteriorAmbientInverse) (x := w) hRootSmooth.continuousAt hInvSmooth.continuousAt
  have hNearRoot : ∀ᶠ w' in 𝓝 w, root (fourInteriorAmbientInverse w') ∈ toricRealCylinderRayRawTarget :=
    hCRoot.eventually (toricRealCylinderRayRawTarget.isOpen.eventually_mem hRootStrip)
  have hNearL : ∀ᶠ w' in 𝓝 w, (fourInteriorAmbientInverse w').2 ∈ l.target :=
    (continuous_snd.continuousAt.comp hInvSmooth.continuousAt).eventually (l.open_target.eventually_mem hLT)
  have hCPoint : ContinuousAt (fun w' => point (fourInteriorAmbientInverse w')) w :=
    ContinuousAt.comp (f := fourInteriorAmbientInverse) (x := w) hPointSmooth.continuousAt hInvSmooth.continuousAt
  have hPS : point v ∈ B.domain := hPoint.symm ▸ hpSheet
  have hNearSheet : ∀ᶠ w' in 𝓝 w, point (fourInteriorAmbientInverse w') ∈ B.domain :=
    hCPoint.eventually (B.domain.isOpen.eventually_mem hPS)
  have hEq (w' : E) (hR : w' ∈ range I) (hT : I.symm w' ∈ c.target)
      (hStrip : root (fourInteriorAmbientInverse w') ∈ toricRealCylinderRayRawTarget)
      (hL : (fourInteriorAmbientInverse w').2 ∈ l.target)
      (hSheet : point (fourInteriorAmbientInverse w') ∈ B.domain) :
      (I ∘ c.symm.trans d ∘ I.symm) w' = F w' := by
    let k := fourInteriorAmbientInverse w'
    let y' := (toricRealCylinderRayRawHomeomorph A a).symm ⟨root k, hStrip⟩
    have hRaw : toricRealCylinderRayRawCoordinates A a y' = root k :=
      congrArg Subtype.val ((toricRealCylinderRayRawHomeomorph A a).apply_symm_apply ⟨root k, hStrip⟩)
    have hp' : point k = y'.val := rayPointFromRaw_eq A a ⟨root k, hStrip⟩
    have hSq : squarePair (root k) = k := by
      apply Prod.ext
      · rfl
      · change (l.symm k.2) ^ 2 = k.2
        have h := l.right_inv (show k.2 ∈ l.target from hL)
        change (l : ℂ → ℂ) (l.symm k.2) = k.2 at h
        rw [hlEq] at h
        exact h
    have hkT : I.symm w' ∈ fourInteriorHalfSpaceChart.target := hT.1
    have hk : fourInteriorHalfSpaceChart k = I.symm w' := by
      have hK : fourInteriorHalfSpaceChart.symm (I.symm w') = k := fourInteriorHalfSpaceChart_inverse_ambient w' hR
      rw [← hK]
      exact fourInteriorHalfSpaceChart.right_inv hkT
    have hChart : c (toricRealCylinderOrbitProjection y'.val) = I.symm w' := by
      change fourInteriorHalfSpaceChart
        (toricRealCylinderRayOrbitChart A hr a x (toricRealCylinderOrbitProjection y'.val)) = _
      rw [toricRealCylinderRayOrbitChart_apply, show toricRealCylinderRaySquareCoordinates A a y' =
        squarePair (toricRealCylinderRayRawCoordinates A a y') from rfl, hRaw, hSq, hk]
    have hSrc : toricRealCylinderOrbitProjection y'.val ∈ c.source := by
      rw [toricRealCylinderRayHalfChart_source]
      exact mem_image_of_mem _ y'.property
    have hBack : c.symm (I.symm w') = toricRealCylinderOrbitProjection (point k) := by
      rw [← hChart, c.left_inv hSrc, hp']
    change I (d (c.symm (I.symm w'))) = _
    rw [hBack]
    change I (B.chart I toricRealCylinderSign toricRealCylinderSign_involutive toricRealCylinderSign_continuous
      (toricRealCylinderOrbitProjection (point k))) = _
    have hApply := B.chart_apply I toricRealCylinderSign toricRealCylinderSign_involutive
      toricRealCylinderSign_continuous (point k) hSheet
    change B.chart I toricRealCylinderSign toricRealCylinderSign_involutive toricRealCylinderSign_continuous
      (toricRealCylinderOrbitProjection (point k)) = e (point k) at hApply
    rw [hApply]
  have hGerm : (I ∘ c.symm.trans d ∘ I.symm) =ᶠ[𝓝[S] w] F := by
    filter_upwards [self_mem_nhdsWithin, hNearRoot.filter_mono nhdsWithin_le_nhds,
      hNearL.filter_mono nhdsWithin_le_nhds, hNearSheet.filter_mono nhdsWithin_le_nhds] with w' hw' hStrip hL hSheet
    exact hEq w' hw'.2 hw'.1.1 hStrip hL hSheet
  exact hF.contDiffWithinAt.congr_of_eventuallyEq hGerm (hEq w hwS.2 hzT hRootStrip hLT (hPoint.symm ▸ hpSheet))

/-- All points of a fixed-ray square chart are modeled in the interior
of the standard half-space. -/
theorem toricRealCylinderRayHalfChart_target_pos {r : Fin 6} (A : ToricRealRayNormData r)
    (hr : r = 0 ∨ r = 5) (a : RayChart r) (x : toricRealCylinderRayDomain a)
    (z : H) (hz : z ∈ (toricRealCylinderRayHalfChart A hr a x).target) :
    0 < z.val 0 := hz.1

set_option maxHeartbeats 8500000 in
/-- The square charts over the same fixed divisor retain their smooth
overlaps after identification with the standard interior half-space model. -/
theorem toricRealCylinderRayHalfChart_transition_contDiffOn {r : Fin 6}
    (A : ToricRealRayNormData r) (hr : r = 0 ∨ r = 5) (a b : RayChart r)
    (x : toricRealCylinderRayDomain a) (y : toricRealCylinderRayDomain b) :
    ContDiffOn ℝ ∞ (I ∘ (toricRealCylinderRayHalfChart A hr a x).symm.trans
      (toricRealCylinderRayHalfChart A hr b y) ∘ I.symm)
      (I.symm ⁻¹' ((toricRealCylinderRayHalfChart A hr a x).symm.trans
        (toricRealCylinderRayHalfChart A hr b y)).source ∩ range I) := by
  let c₀ := toricRealCylinderRayOrbitChart A hr a x
  let d₀ := toricRealCylinderRayOrbitChart A hr b y
  let c := toricRealCylinderRayHalfChart A hr a x
  let d := toricRealCylinderRayHalfChart A hr b y
  let S := I.symm ⁻¹' (c.symm.trans d).source ∩ range I
  intro w hw
  have hwS : w ∈ S := hw
  let z := I.symm w
  let u := fourInteriorAmbientInverse w
  have huEq : fourInteriorHalfSpaceChart.symm z = u := fourInteriorHalfSpaceChart_inverse_ambient w hwS.2
  have hzT : z ∈ c.target := hwS.1.1
  have hPos : 0 < w 0 := by
    have h := toricRealCylinderRayHalfChart_target_pos A hr a x z hzT
    rwa [show z.val = w from I.right_inv hwS.2] at h
  have huT : u ∈ c₀.target := huEq ▸ hzT.2
  have huB : c₀.symm u ∈ d₀.source := by
    have h : c.symm z ∈ d.source := hwS.1.2
    change (c₀.symm (fourInteriorHalfSpaceChart.symm z)) ∈ d.source at h
    rw [huEq] at h
    exact h.1
  have hu : u ∈ (c₀.symm.trans d₀).source := ⟨huT, huB⟩
  have hC := (toricRealCylinderRayOrbitChart_transition_contDiffOn A hr a b x y).contDiffAt
    ((c₀.symm.trans d₀).open_source.mem_nhds hu)
  let F (v : E) := fourInteriorAmbient ((c₀.symm.trans d₀) (fourInteriorAmbientInverse v))
  have hF : ContDiffAt ℝ ∞ F w := by
    have h1 := hC.comp w (fourInteriorAmbientInverse_contDiffAt w hPos)
    have h2 := fourInteriorAmbient_contDiff.contDiffAt.comp w h1
    exact h2
  have hEq (v : E) (hv : v ∈ S) : (I ∘ c.symm.trans d ∘ I.symm) v = F v := by
    change fourInteriorAmbient (d₀ (c₀.symm (fourInteriorHalfSpaceChart.symm (I.symm v)))) = F v
    rw [fourInteriorHalfSpaceChart_inverse_ambient v hv.2]
    rfl
  exact hF.contDiffWithinAt.congr hEq (hEq w hwS)

end

end Uniruledness.AbelianCover
