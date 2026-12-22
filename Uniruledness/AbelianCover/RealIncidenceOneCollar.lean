import Uniruledness.AbelianCover.RealIncidenceBoundaryEndpoints
import Uniruledness.AbelianCover.ToricRealCylinderProductCollar
import Uniruledness.AbelianCover.CompactLocalDiffeomorphNeighborhood
import Uniruledness.AbelianCover.SmoothProductCollarRestriction

/-!
# Uniform smooth collar of the real incidence bordism at the toric endpoint
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology TopologicalSpace Uniruledness.AppendixA
open scoped ContDiff Manifold Topology LinearAlgebra.Projectivization

noncomputable section

private abbrev M := ↥normalizationRealIncidence
private abbrev X := ToricRealCylinder
private abbrev R := ↥toricRealPoints
private abbrev U := Fin 3 → ℝ
private abbrev H := EuclideanHalfSpace 4
private abbrev H1 := EuclideanHalfSpace 1
private abbrev I := 𝓡∂ 4
private abbrev J := 𝓘(ℝ, U)
private abbrev K := J.prod (𝓡∂ 1)

local instance incidenceOneCollarToricT2 : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) := complexProjectivization_t2Space ToricHomogeneousIndex
local instance incidenceOneCollarRadicalT2 : T2Space (ℙ ℂ (Fin 4 → ℂ)) := complexProjectivization_t2Space (Fin 4)
local instance incidenceOneCollarMCharts : ChartedSpace H M := normalizationRealIncidenceChartedSpace
local instance incidenceOneCollarMManifold : IsManifold I ∞ M := normalizationRealIncidence_isManifold
local instance incidenceOneCollarXCharts : ChartedSpace H X := toricRealCylinderChartedSpace
local instance incidenceOneCollarXManifold : IsManifold I ∞ X := toricRealCylinder_isManifold
local instance incidenceOneCollarRCharts : ChartedSpace U R := toricFixedRealChartedSpace
local instance incidenceOneCollarRManifold : IsManifold J ∞ R := toricFixedRealPoints_isManifold

/-- Projection from the real incidence deformation to ordinary toric
cylinder coordinates, with the same normalized time. -/
def normalizationRealIncidenceCylinderProjection (p : M) : X :=
  (p.val.2.1, toricRealCylinderTimeHomeomorph.symm p.val.1)

theorem normalizationRealIncidenceCylinderProjection_continuous :
    Continuous normalizationRealIncidenceCylinderProjection :=
  (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
    (toricRealCylinderTimeHomeomorph.symm.continuous.comp (continuous_fst.comp continuous_subtype_val))

@[simp] theorem normalizationRealIncidenceCylinderProjection_time (p : M) :
    cylinderTime (normalizationRealIncidenceCylinderProjection p) = p.val.1.val :=
  congrArg Subtype.val (toricRealCylinderTimeHomeomorph.apply_symm_apply p.val.1)

set_option maxHeartbeats 10000000 in
/-- At parameter one the genuine incidence projection is a local
diffeomorphism of manifolds with boundary. -/
theorem normalizationRealIncidenceCylinderProjection_isLocalDiffeomorphAt_one (p : M)
    (ht : p.val.1.val = 1) :
    IsLocalDiffeomorphAt I I ∞ normalizationRealIncidenceCylinderProjection p := by
  let g := normalizationRealIncidenceCylinderProjection
  obtain ⟨A, hA⟩ := realIncidenceChartData_exists_one_baseChart p ht
  let c := A.halfChart true
  let e := toricRealCylinderHalfChart A.vertex true
  have hc : p ∈ c.source := A.one_center_mem_halfChart ht
  have hca : c ∈ IsManifold.maximalAtlas I ∞ M := A.halfChart_mem_maximalAtlas true
  have hea : e ∈ IsManifold.maximalAtlas I ∞ X :=
    (contDiffGroupoid ∞ I).subset_maximalAtlas ⟨(A.vertex, true), rfl⟩
  let C : PartialDiffeomorph I I M H ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hca
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hca }
  let E : PartialDiffeomorph I I X H ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hea
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hea }
  have hCoords (q : M) (hq : q ∈ c.source) : g q ∈ e.source ∧ e (g q) = c q := by
    have hS := A.halfChart_base_source true hq
    have hT := normalizationRealIncidenceCylinderProjection_time q
    have he : g q ∈ e.source := by
      apply (toricRealCylinderHalfChart_source_iff A.vertex true (g q)).mpr
      exact ⟨hS.1, by rw [hT]; exact hS.2⟩
    refine ⟨he, I.injective ?_⟩
    rw [cylinderHalfChart_coords, A.halfChart_base_model_apply true hA hq, hT]
    rfl
  refine ⟨C.trans E.symm, ⟨hc, ?_⟩, ?_⟩
  · change c p ∈ e.target
    rw [← (hCoords p hc).2]
    exact e.map_source (hCoords p hc).1
  · intro q hq
    change g q = e.symm (c q)
    rw [← (hCoords q hq.1).2, e.left_inv (hCoords q hq.1).1]

/-- Inward collar time at the toric endpoint of the incidence deformation. -/
def normalizationRealIncidenceOneTime (p : M) : ℝ := 2 * (1 - p.val.1.val)

theorem normalizationRealIncidenceOneTime_continuous : Continuous normalizationRealIncidenceOneTime :=
  continuous_const.mul (continuous_const.sub
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))

def toricRealCylinderInwardTime (x : X) : ℝ := 1 - x.2.val

theorem toricRealCylinderInwardTime_continuous : Continuous toricRealCylinderInwardTime :=
  continuous_const.sub (continuous_subtype_val.comp continuous_snd)

theorem normalizationRealIncidenceCylinderProjection_inwardTime (p : M) :
    toricRealCylinderInwardTime (normalizationRealIncidenceCylinderProjection p) = normalizationRealIncidenceOneTime p := by
  change 1 - (2 * p.val.1.val - 1) = 2 * (1 - p.val.1.val)
  ring

private theorem oneEndpoint_injective :
    InjOn normalizationRealIncidenceCylinderProjection {p : M | p.val.1.val = 1} := by
  intro p hp q hq he
  have ht : p.val.1 = ⟨1, by simp⟩ := Subtype.ext hp
  have ht' : q.val.1 = ⟨1, by simp⟩ := Subtype.ext hq
  have hY : p.val.2.1 = q.val.2.1 := congrArg (Prod.fst : X → R) he
  have hR : p.val.2.2 = toricRealBranchProjectiveMap p.val.2.1 := by
    have h := p.property
    change realProjectiveCubicMap p.val.1 p.val.2.2 = _ at h
    rw [ht, realProjectiveCubicMap_one] at h
    exact h
  have hR' : q.val.2.2 = toricRealBranchProjectiveMap q.val.2.1 := by
    have h := q.property
    change realProjectiveCubicMap q.val.1 q.val.2.2 = _ at h
    rw [ht', realProjectiveCubicMap_one] at h
    exact h
  apply Subtype.ext
  exact Prod.ext (ht.trans ht'.symm) (Prod.ext hY (hR.trans ((congrArg toricRealBranchProjectiveMap hY).trans hR'.symm)))

/-- A nonnegative continuous time coordinate on a compact space has a
uniform small sublevel inside any open neighborhood of its zero set. -/
theorem compact_open_contains_small_nonnegative_sublevel {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (r : P → ℝ) (hr : Continuous r) (h0 : ∀ p, 0 ≤ r p) (V : Set P) (hV : IsOpen V)
    (hZero : ∀ p, r p = 0 → p ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p, r p < ε → p ∈ V := by
  by_cases hNE : Vᶜ.Nonempty
  · obtain ⟨p, hp, hMin⟩ := hV.isClosed_compl.isCompact.exists_isMinOn hNE hr.continuousOn
    have hPos : 0 < r p := lt_of_le_of_ne (h0 p) (fun he => hp (hZero p he.symm))
    refine ⟨r p, hPos, ?_⟩
    intro q hq
    by_contra h
    exact (not_lt_of_ge (hMin h)) hq
  · refine ⟨1, by norm_num, ?_⟩
    intro p _
    by_contra h
    exact hNE ⟨p, h⟩

/-- A uniform smooth open inverse of the projection exists on a whole
collar of the compact endpoint. The two small time strips are contained
in its source and target. -/
theorem normalizationRealIncidenceOne_exists_uniform_inverse :
    ∃ (r : ℝ) (e : OpenPartialHomeomorph M X), 0 < r ∧ r < 1 / 2 ∧
      (∀ p, normalizationRealIncidenceOneTime p < r → p ∈ e.source) ∧
      (∀ x, toricRealCylinderInwardTime x < r → x ∈ e.target) ∧
      (e : M → X) = normalizationRealIncidenceCylinderProjection ∧
      ContMDiffOn I I ∞ e e.source ∧ ContMDiffOn I I ∞ e.symm e.target := by
  letI : Nonempty M := ⟨normalizationRealIncidenceOneInclusion (toricRealVertexMap 7 0)⟩
  letI : CompactSpace X := toricRealCylinder_compactSpace
  let C : Set M := {p | p.val.1.val = 1}
  have hT : Continuous (fun p : M => p.val.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hC : IsCompact C := (isClosed_eq hT continuous_const).isCompact
  obtain ⟨e, hSource, _, _, he, hSmooth, hInv⟩ :=
    exists_openPartialHomeomorph_near_compact I I normalizationRealIncidenceCylinderProjection
      hC isOpen_univ (subset_univ _) oneEndpoint_injective
      (fun p => normalizationRealIncidenceCylinderProjection_isLocalDiffeomorphAt_one p.val p.property)
  obtain ⟨δ, hδ, hM⟩ := compact_open_contains_small_nonnegative_sublevel
    normalizationRealIncidenceOneTime normalizationRealIncidenceOneTime_continuous
    (fun p => by change 0 ≤ 2 * (1 - p.val.1.val); linarith [p.val.1.property.2])
    e.source e.open_source (fun p hp => hSource (by
      change p.val.1.val = 1
      change 2 * (1 - p.val.1.val) = 0 at hp
      linarith))
  obtain ⟨ε, hε, hX⟩ := compact_open_contains_small_nonnegative_sublevel
    toricRealCylinderInwardTime toricRealCylinderInwardTime_continuous
    (fun x => by change 0 ≤ 1 - x.2.val; linarith [x.2.property.2])
    e.target e.open_target (fun x hx => by
      let p := normalizationRealIncidenceOneInclusion x.1
      have hp : p ∈ C := rfl
      have hG : normalizationRealIncidenceCylinderProjection p = x := by
        apply Prod.ext
        · rfl
        apply Subtype.ext
        change (2 * 1 - 1 : ℝ) = x.2.val
        change 1 - x.2.val = 0 at hx
        linarith
      have hEq : e p = x := (congrFun he p).trans hG
      rw [← hEq]
      exact e.map_source (hSource hp))
  let r := min (1 / 4 : ℝ) (min δ ε)
  have hr : 0 < r := lt_min (by norm_num) (lt_min hδ hε)
  have hr₁ : r < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hrδ : r ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hrε : r ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨r, e, hr, hr₁, fun p hp => hM p (hp.trans_le hrδ),
    fun x hx => hX x (hx.trans_le hrε), he, hSmooth, hInv⟩


/-- The standard half-line time strip of width r at either endpoint. -/
def realFillingCollarTime (r : ℝ) : Opens H1 :=
  ⟨{t | t.val 0 < r}, isOpen_lt
    ((continuous_apply 0).comp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).continuous.comp continuous_subtype_val))
    continuous_const⟩

set_option maxHeartbeats 20000000 in
/-- A uniform ordinary product collar of the toric endpoint of the
incidence bordism. Its image is the entire indicated inward-time strip,
and its toric and time coordinates are the original projection. -/
theorem normalizationRealIncidenceOne_exists_productCollar :
    ∃ (r : ℝ) (hr : 0 < r), r < 1 / 2 ∧
      ∃ (V : Opens M) (D : (R × realFillingCollarTime r) ≃ₘ^∞⟮K, I⟯ V),
        (V : Set M) = {p | normalizationRealIncidenceOneTime p < r} ∧
        (∀ p, normalizationRealIncidenceOneTime (D p).val = p.2.val.val 0) ∧
        (∀ p, (D p).val.val.2.1 = p.1) ∧
        ∀ y : R, (D (y, ⟨0, hr⟩)).val = normalizationRealIncidenceOneInclusion y := by
  obtain ⟨r, e, hr, hrsmall, hM, hX, he, hSmooth, hInv⟩ :=
    normalizationRealIncidenceOne_exists_uniform_inverse
  let S := realFillingCollarTime r
  have hST : S ≤ toricRealCylinderCollarTime := fun x hx => (show x.val 0 < r from hx).trans hrsmall
  let D₀ := restrictSmoothProductCollar toricRealCylinderProductCollarDiffeomorph S hST
  let g (p : R × S) : X := (D₀ p).val
  have hG : IsLocalDiffeomorph K I ∞ g := isLocalDiffeomorph_inclusion_comp_diffeomorph _ D₀
  have hCoord (p : R × S) :
      (g p).1 = p.1 ∧ toricRealCylinderInwardTime (g p) = p.2.val.val 0 := by
    change p.1 = p.1 ∧ 1 - (1 - p.2.val.val 0) = p.2.val.val 0
    exact ⟨rfl, by ring⟩
  have hTarget (p : R × S) : g p ∈ e.target :=
    hX _ ((hCoord p).2.symm ▸ p.2.property)
  let B : PartialDiffeomorph I I M X ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := hSmooth
      contMDiffOn_invFun := hInv }
  let F (p : R × S) : M := e.symm (g p)
  have hF : IsLocalDiffeomorph K I ∞ F :=
    fun p => (hG p).comp _ _ (B.symm.isLocalDiffeomorphAt _ _ _ (hTarget p))
  have hGInj : Function.Injective g :=
    fun _ _ h => D₀.injective (Subtype.ext h)
  have hFInj : Function.Injective F :=
    fun p q h => hGInj (e.symm.injOn (hTarget p) (hTarget q) h)
  let D := IsLocalDiffeomorph.diffeomorphToOpenRange hF hFInj
  have hBack (p : R × S) : normalizationRealIncidenceCylinderProjection (F p) = g p := by
    rw [← he]
    exact e.right_inv (hTarget p)
  have hTime (p : R × S) : normalizationRealIncidenceOneTime (F p) = p.2.val.val 0 := by
    rw [← normalizationRealIncidenceCylinderProjection_inwardTime, hBack]
    exact (hCoord p).2
  have hBase (p : R × S) : (F p).val.2.1 = p.1 :=
    (congrArg (Prod.fst : X → R) (hBack p)).trans (hCoord p).1
  have hImage : (hF.image : Set M) = {p | normalizationRealIncidenceOneTime p < r} := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      change normalizationRealIncidenceOneTime (F q) < r
      rw [hTime]
      exact q.2.property
    · intro hp
      have hSrc : p ∈ e.source := hM p hp
      let x := e p
      have ht : toricRealCylinderInwardTime x = normalizationRealIncidenceOneTime p := by
        change toricRealCylinderInwardTime (e p) = _
        rw [he, normalizationRealIncidenceCylinderProjection_inwardTime]
      have hPos : x ∈ toricRealCylinderPositiveRegion := by
        change (1 / 2 : ℝ) < x.2.val
        have hLess : toricRealCylinderInwardTime x < r := ht.symm ▸ hp
        change 1 - x.2.val < r at hLess
        linarith
      let q := toricRealCylinderProductCollarInverse ⟨x, hPos⟩
      have hTimeQ : q.2.val.val 0 = toricRealCylinderInwardTime x := rfl
      let q' : R × S := (q.1, ⟨q.2.val, by change q.2.val.val 0 < r; rw [hTimeQ, ht]; exact hp⟩)
      have hIn : (q'.1, Opens.inclusion hST q'.2) = q := Prod.ext rfl (Subtype.ext rfl)
      have hg : g q' = x := by
        change (toricRealCylinderProductCollarMap (q'.1, Opens.inclusion hST q'.2)).val = x
        rw [hIn, toricRealCylinderProductCollar_right_inv]
      refine ⟨q', ?_⟩
      change e.symm (g q') = p
      rw [hg]
      exact e.left_inv hSrc
  refine ⟨r, hr, hrsmall, hF.image, D, hImage, hTime, hBase, ?_⟩
  intro y
  let q : R × S := (y, ⟨0, hr⟩)
  have ht : normalizationRealIncidenceOneTime (F q) = 0 := hTime q
  have ht' : (F q).val.1 = ⟨1, by simp⟩ := by
    apply Subtype.ext
    change 2 * (1 - (F q).val.1.val) = 0 at ht
    change (F q).val.1.val = 1
    linarith
  have hy : (F q).val.2.1 = y := hBase q
  have hRad : (F q).val.2.2 = toricRealBranchProjectiveMap y := by
    have h := (F q).property
    change realProjectiveCubicMap (F q).val.1 (F q).val.2.2 = _ at h
    rw [ht', realProjectiveCubicMap_one, hy] at h
    exact h
  change F q = normalizationRealIncidenceOneInclusion y
  exact Subtype.ext (Prod.ext ht' (Prod.ext hy hRad))

end

end Uniruledness.AbelianCover
