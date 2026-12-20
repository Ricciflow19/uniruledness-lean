import Uniruledness.AbelianCover.ToricRealCylinderQuotientHalfCharts
import Uniruledness.AbelianCover.ToricRealCylinderResolvedTopology
import Uniruledness.AbelianCover.RestrictedQuotientChartTransitions

/-!
# The smooth compact toric cylinder orbit away from the isolated singular point
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology TopologicalSpace Uniruledness.AppendixA
open scoped ContDiff Manifold Topology LinearAlgebra.Projectivization

noncomputable section

private abbrev X := ToricRealCylinder
private abbrev Q := ToricRealCylinderOrbit
private abbrev P := ↥toricRealCylinderPuncturedOrbit
private abbrev H := EuclideanHalfSpace 4
private abbrev I := 𝓡∂ 4
private abbrev D (r : Fin 6) := ↥(toricRealRayDivisor r)
private abbrev RayChart (r : Fin 6) := {p : MaximalChart × Fin 3 // chartFacet p.1 p.2 = r}

local instance toricRealCylinderPuncturedOrbitManifoldLocalInstance1 : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) := complexProjectivization_t2Space ToricHomogeneousIndex
local instance toricRealCylinderPuncturedOrbitManifoldLocalInstance2 : T2Space Q := toricRealCylinderOrbit_t2Space
local instance toricRealCylinderPuncturedOrbitManifoldLocalInstance3 : CompactSpace Q := toricRealCylinderOrbit_compactSpace
local instance toricRealCylinderPuncturedOrbitManifoldLocalInstance4 : ChartedSpace H X := toricRealCylinderChartedSpace
local instance toricRealCylinderPuncturedOrbitManifoldLocalInstance5 : IsManifold I ∞ X := toricRealCylinder_isManifold

private def fixedRayIndex (b : Bool) : Fin 6 := if b then 5 else 0

private theorem fixedRayIndex_mem (b : Bool) : fixedRayIndex b = 0 ∨ fixedRayIndex b = 5 := by
  cases b <;> simp [fixedRayIndex]

private def fixedRayOrbitMap (b : Bool) (p : D (fixedRayIndex b)) : Q :=
  toricRealCylinderOrbitProjection (p.val, ⟨0, by norm_num⟩)

private def fixedRayOrbitSet (b : Bool) : Set Q := range (fixedRayOrbitMap b)

private theorem fixedRayOrbitSet_isCompact (b : Bool) : IsCompact (fixedRayOrbitSet b) := by
  letI := toricRealRayDivisor_compactSpace (fixedRayIndex b)
  have h : Continuous (fixedRayOrbitMap b) :=
    (involutionOrbitMap_continuous toricRealCylinderSign toricRealCylinderSign_involutive).comp
      (continuous_subtype_val.prodMk continuous_const)
  exact isCompact_range h

private theorem fixedRayOrbitSet_disjoint :
    Disjoint (fixedRayOrbitSet false) (fixedRayOrbitSet true) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p, rfl⟩ ⟨q, he⟩
  have h := (involutionOrbitMap_eq_iff toricRealCylinderSign toricRealCylinderSign_involutive
    (p.val, ⟨0, by norm_num⟩) (q.val, ⟨0, by norm_num⟩)).mp he.symm
  have hFix : toricRealCylinderSign (p.val, ⟨0, by norm_num⟩) = (p.val, ⟨0, by norm_num⟩) := by
    apply Prod.ext
    · exact toricRealSignInvolution_fixedRay (fixedRayIndex false) (fixedRayIndex_mem false) p
    · apply Subtype.ext
      exact neg_zero
  have hEq : q.val = p.val := by
    rcases h with h | h
    · exact congrArg Prod.fst h
    · exact congrArg Prod.fst (h.trans hFix)
  have h₀ : p.val ∈ toricRealRayDivisor 0 := p.property
  have h₅ : q.val ∈ toricRealRayDivisor 5 := q.property
  exact Set.disjoint_left.mp toricRealSign_fixedDivisors_disjoint h₀ (hEq ▸ h₅)

private theorem fixedRayOrbitOpen_exists :
    ∃ U V : Opens Q, fixedRayOrbitSet false ⊆ U ∧ fixedRayOrbitSet true ⊆ V ∧
      Disjoint (U : Set Q) V := by
  obtain ⟨U, V, hU, hV, h₀, h₁, hD⟩ := normal_separation (fixedRayOrbitSet_isCompact false).isClosed
    (fixedRayOrbitSet_isCompact true).isClosed fixedRayOrbitSet_disjoint
  exact ⟨⟨U, hU⟩, ⟨V, hV⟩, h₀, h₁, hD⟩

private def fixedRayOpen (b : Bool) : Opens Q :=
  if b then fixedRayOrbitOpen_exists.choose_spec.choose else fixedRayOrbitOpen_exists.choose

private theorem fixedRayOpen_contains (b : Bool) : fixedRayOrbitSet b ⊆ fixedRayOpen b := by
  cases b
  · exact fixedRayOrbitOpen_exists.choose_spec.choose_spec.1
  · exact fixedRayOrbitOpen_exists.choose_spec.choose_spec.2.1

private theorem fixedRayOpen_disjoint :
    Disjoint (fixedRayOpen false : Set Q) (fixedRayOpen true : Set Q) :=
  fixedRayOrbitOpen_exists.choose_spec.choose_spec.2.2

private theorem fixedRayOpen_disjoint_of_ne (b c : Bool) (h : b ≠ c) :
    Disjoint (fixedRayOpen b : Set Q) (fixedRayOpen c : Set Q) := by
  cases b <;> cases c
  · exact (h rfl).elim
  · exact fixedRayOpen_disjoint
  · exact fixedRayOpen_disjoint.symm
  · exact (h rfl).elim

private def normData (b : Bool) := Classical.choice (toricRealRayNormData_exists (fixedRayIndex b))

private theorem puncturedOrbit_nonempty : Nonempty P := by
  let p : X := (toricRealSignIsolatedPoint, ⟨1, by norm_num⟩)
  refine ⟨⟨toricRealCylinderOrbitProjection p, ?_⟩⟩
  intro h
  change toricRealCylinderOrbitProjection p = toricRealCylinderOrbitProjection toricRealCylinderIsolatedPoint at h
  rcases (involutionOrbitMap_eq_iff toricRealCylinderSign toricRealCylinderSign_involutive
    toricRealCylinderIsolatedPoint p).mp h.symm with h | h
  · have he := congrArg (fun p : X => p.2.val) h
    change (1 : ℝ) = 0 at he
    norm_num at he
  · rw [toricRealCylinderIsolatedPoint_fixed] at h
    have he := congrArg (fun p : X => p.2.val) h
    change (1 : ℝ) = 0 at he
    norm_num at he

private structure FixedRayChartIndex where
  tag : Bool
  chart : RayChart (fixedRayIndex tag)
  center : toricRealCylinderRayDomain chart

private abbrev ChartIndex := Sum ToricRealCylinderFreeSheet FixedRayChartIndex

private def rayHalfChart (a : FixedRayChartIndex) : OpenPartialHomeomorph Q H :=
  toricRealCylinderRayHalfChart (normData a.tag) (fixedRayIndex_mem a.tag) a.chart a.center

/-- The chart family on the punctured orbit comprises the ordinary free
sheets and the square charts restricted to disjoint neighborhoods of the
two fixed divisors. -/
def toricRealCylinderPuncturedOrbitChart (i : ChartIndex) : OpenPartialHomeomorph P H :=
  match i with
  | Sum.inl A => restrictedQuotientChart toricRealCylinderPuncturedOrbit puncturedOrbit_nonempty
      (toricRealCylinderFreeOrbitChart A) ⊤
  | Sum.inr A => restrictedQuotientChart toricRealCylinderPuncturedOrbit puncturedOrbit_nonempty
      (rayHalfChart A) (fixedRayOpen A.tag)

set_option maxHeartbeats 10000000 in
/-- The free and squared coordinate charts cover every orbit except the
isolated point which is replaced by the separate quadratic resolution. -/
theorem toricRealCylinderPuncturedOrbitChart_cover (p : P) :
    ∃ i : ChartIndex, p ∈ (toricRealCylinderPuncturedOrbitChart i).source := by
  obtain ⟨x, hx⟩ := involutionOrbitMap_surjective toricRealCylinderSign toricRealCylinderSign_involutive p.val
  have hOrbit : toricRealCylinderOrbitProjection x = p.val := hx
  by_cases hFree : toricRealCylinderSign x ≠ x
  · obtain ⟨A, hA⟩ := involutionLocalFreeSheet_exists I toricRealCylinderSign toricRealCylinderSign_continuous x hFree
    refine ⟨Sum.inl A, ?_⟩
    change p ∈ (restrictedQuotientChart toricRealCylinderPuncturedOrbit puncturedOrbit_nonempty
      (toricRealCylinderFreeOrbitChart A) ⊤).source
    rw [restrictedQuotientChart_source]
    refine ⟨?_, mem_univ _⟩
    change p.val ∈ (A.chart I toricRealCylinderSign toricRealCylinderSign_involutive toricRealCylinderSign_continuous).source
    rw [A.chart_source I toricRealCylinderSign toricRealCylinderSign_involutive toricRealCylinderSign_continuous, ← hOrbit]
    exact ⟨x, hA ▸ A.center.property, rfl⟩
  · have hFix : toricRealCylinderSign x = x := not_ne_iff.mp hFree
    obtain ⟨ht, h⟩ := (toricRealCylinderSign_fixed_iff x).mp hFix
    have hTime : x.2.val ∈ Ioo (-1 : ℝ) 1 := by rw [ht]; norm_num
    have hRay : ∃ b : Bool, x.1 ∈ toricRealRayDivisor (fixedRayIndex b) := by
      rcases h with (h₀ | h₅) | hIsolated
      · exact ⟨false, h₀⟩
      · exact ⟨true, h₅⟩
      · have hEq : x = toricRealCylinderIsolatedPoint := Prod.ext hIsolated (Subtype.ext ht)
        exact (p.property (hOrbit.symm.trans (congrArg toricRealCylinderOrbitProjection hEq))).elim
    obtain ⟨b, hb⟩ := hRay
    obtain ⟨i, k, z, hk, hz, he⟩ := hb
    let a : RayChart (fixedRayIndex b) := ⟨(i, k), hk⟩
    let y : toricRealCylinderRayDomain a := ⟨x, he ▸ (toricRealVertexChart i).map_target (by simp), hTime⟩
    let B : FixedRayChartIndex := ⟨b, a, y⟩
    refine ⟨Sum.inr B, ?_⟩
    change p ∈ (restrictedQuotientChart toricRealCylinderPuncturedOrbit puncturedOrbit_nonempty
      (rayHalfChart B) (fixedRayOpen b)).source
    rw [restrictedQuotientChart_source]
    refine ⟨?_, ?_⟩
    · change p.val ∈ (toricRealCylinderRayHalfChart (normData b) (fixedRayIndex_mem b) a y).source
      rw [toricRealCylinderRayHalfChart_source, ← hOrbit]
      exact ⟨x, y.property, rfl⟩
    · apply fixedRayOpen_contains b
      refine ⟨⟨x.1, ⟨i, k, z, hk, hz, he⟩⟩, ?_⟩
      unfold fixedRayOrbitMap
      have hCenter : ((x.1, ⟨0, by norm_num⟩) : X) = x := Prod.ext rfl (Subtype.ext ht.symm)
      exact (congrArg toricRealCylinderOrbitProjection hCenter).trans hOrbit

/-- The punctured actual toric orbit space now has a standard half-space atlas. -/
@[instance_reducible]
def toricRealCylinderPuncturedOrbitChartedSpace : ChartedSpace H P where
  atlas := range toricRealCylinderPuncturedOrbitChart
  chartAt p := toricRealCylinderPuncturedOrbitChart (toricRealCylinderPuncturedOrbitChart_cover p).choose
  mem_chart_source p := (toricRealCylinderPuncturedOrbitChart_cover p).choose_spec
  chart_mem_atlas p := mem_range_self _

set_option maxHeartbeats 14000000 in
/-- The punctured sign-reflection orbit of the actual compact toric
cylinder is a genuine smooth four-manifold with boundary. -/
theorem toricRealCylinderPuncturedOrbit_isManifold :
    letI := toricRealCylinderPuncturedOrbitChartedSpace
    IsManifold I ∞ P := by
  let := toricRealCylinderPuncturedOrbitChartedSpace
  apply isManifold_of_contDiffOn
  intro c d hc hd
  obtain ⟨i, rfl⟩ := hc
  obtain ⟨j, rfl⟩ := hd
  rcases i with A | A <;> rcases j with B | B
  · exact restrictedQuotientChart_transition_contDiffOn I toricRealCylinderPuncturedOrbit puncturedOrbit_nonempty
      (toricRealCylinderFreeOrbitChart A) (toricRealCylinderFreeOrbitChart B) ⊤ ⊤
      (InvolutionLocalFreeSheet.chart_transition_contDiffOn I toricRealCylinderSign toricRealCylinderSign_involutive
        toricRealCylinderSign_continuous A B toricRealCylinderSign_contMDiff)
  · exact restrictedQuotientChart_transition_contDiffOn I toricRealCylinderPuncturedOrbit puncturedOrbit_nonempty
      (toricRealCylinderFreeOrbitChart A) (rayHalfChart B) ⊤ (fixedRayOpen B.tag)
      (toricRealCylinderFreeToRay_transition_contDiffOn A (normData B.tag) (fixedRayIndex_mem B.tag) B.chart B.center)
  · exact restrictedQuotientChart_transition_contDiffOn I toricRealCylinderPuncturedOrbit puncturedOrbit_nonempty
      (rayHalfChart A) (toricRealCylinderFreeOrbitChart B) (fixedRayOpen A.tag) ⊤
      (toricRealCylinderRayToFree_transition_contDiffOn B (normData A.tag) (fixedRayIndex_mem A.tag) A.chart A.center)
  · rcases A with ⟨b, a, x⟩
    rcases B with ⟨c, d, y⟩
    by_cases h : b = c
    · subst c
      exact restrictedQuotientChart_transition_contDiffOn I toricRealCylinderPuncturedOrbit puncturedOrbit_nonempty
        (rayHalfChart ⟨b, a, x⟩) (rayHalfChart ⟨b, d, y⟩) (fixedRayOpen b) (fixedRayOpen b)
        (toricRealCylinderRayHalfChart_transition_contDiffOn (normData b) (fixedRayIndex_mem b) a d x y)
    · exact restrictedQuotientChart_transition_disjoint I toricRealCylinderPuncturedOrbit puncturedOrbit_nonempty
        (rayHalfChart ⟨b, a, x⟩) (rayHalfChart ⟨c, d, y⟩) (fixedRayOpen b) (fixedRayOpen c)
        (fixedRayOpen_disjoint_of_ne b c h)

/-- The free local quotient chart regarded as a chart on the punctured orbit space. -/
def toricRealCylinderPuncturedFreeChart (A : ToricRealCylinderFreeSheet) : OpenPartialHomeomorph P H :=
  toricRealCylinderPuncturedOrbitChart (Sum.inl A)

theorem toricRealCylinderPuncturedFreeChart_mem_atlas (A : ToricRealCylinderFreeSheet) :
    letI := toricRealCylinderPuncturedOrbitChartedSpace
    toricRealCylinderPuncturedFreeChart A ∈ atlas H P := by
  letI := toricRealCylinderPuncturedOrbitChartedSpace
  exact mem_range_self (Sum.inl A)

theorem toricRealCylinderPuncturedFreeChart_source_iff (A : ToricRealCylinderFreeSheet) (p : P) :
    p ∈ (toricRealCylinderPuncturedFreeChart A).source ↔ p.val ∈ toricRealCylinderOrbitProjection '' A.domain := by
  change p ∈ (restrictedQuotientChart toricRealCylinderPuncturedOrbit puncturedOrbit_nonempty
    (toricRealCylinderFreeOrbitChart A) ⊤).source ↔ _
  rw [restrictedQuotientChart_source]
  change (p.val ∈ (toricRealCylinderFreeOrbitChart A).source ∧ p.val ∈ (⊤ : Opens Q)) ↔ _
  rw [show (toricRealCylinderFreeOrbitChart A).source = _ from A.chart_source I toricRealCylinderSign
    toricRealCylinderSign_involutive toricRealCylinderSign_continuous]
  change (p.val ∈ toricRealCylinderOrbitProjection '' A.domain ∧ True) ↔ _
  exact ⟨And.left, fun h => ⟨h, trivial⟩⟩

theorem toricRealCylinderPuncturedFreeChart_apply (A : ToricRealCylinderFreeSheet) (p : P)
    (x : X) (hx : x ∈ A.domain) (he : p.val = toricRealCylinderOrbitProjection x) :
    toricRealCylinderPuncturedFreeChart A p = A.ambientChart x := by
  change toricRealCylinderFreeOrbitChart A p.val = _
  rw [he]
  exact A.chart_apply I toricRealCylinderSign toricRealCylinderSign_involutive toricRealCylinderSign_continuous x hx

/-- The inverse free chart on the punctured orbit has the explicit
representative supplied by the original ambient cylinder chart. -/
theorem toricRealCylinderPuncturedFreeChart_inverse (A : ToricRealCylinderFreeSheet) (z : H)
    (hz : z ∈ (toricRealCylinderPuncturedFreeChart A).target) :
    z ∈ A.ambientChart.target ∧ A.ambientChart.symm z ∈ A.domain ∧
      ((toricRealCylinderPuncturedFreeChart A).symm z).val =
        toricRealCylinderOrbitProjection (A.ambientChart.symm z) := by
  have h := restrictedQuotientChart_inverse toricRealCylinderPuncturedOrbit puncturedOrbit_nonempty
    (toricRealCylinderFreeOrbitChart A) ⊤ z hz
  obtain ⟨hT, hS, he⟩ := A.chart_inverse I toricRealCylinderSign toricRealCylinderSign_involutive
    toricRealCylinderSign_continuous z h.1
  exact ⟨hT, hS, h.2.trans he⟩


/-- In a smooth four-dimensional half-space atlas, an interior point is
characterized by strict positivity of its first chart coordinate. -/
theorem fourHalfSpace_isInteriorPoint_iff_of_mem_atlas {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (e : OpenPartialHomeomorph M H) (x : M) (he : e ∈ atlas H M) (hx : x ∈ e.source) :
    I.IsInteriorPoint x ↔ 0 < (e x).val 0 := by
  rw [I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he hx]
  have h : e.extend I x ∈ interior (e.extend I).target ↔ e.extend I x ∈ interior (range I) :=
    ⟨fun hz => e.interior_extend_target_subset_interior_range (I := I) hz,
      e.mem_interior_extend_target (e.map_source hx)⟩
  rw [h, interior_range_modelWithCornersEuclideanHalfSpace]
  rfl

local instance toricRealCylinderPuncturedOrbitChartedLocal : ChartedSpace H P :=
  toricRealCylinderPuncturedOrbitChartedSpace
local instance toricRealCylinderPuncturedOrbitManifoldLocal : IsManifold I ∞ P :=
  toricRealCylinderPuncturedOrbit_isManifold

set_option maxHeartbeats 10000000 in
/-- The punctured orbit has boundary precisely over the two outer
time faces of the cylinder, which the sign action identifies. The
fixed-divisor square charts are entirely interior. -/
theorem toricRealCylinderPuncturedOrbit_isBoundaryPoint_iff (p : P) (x : X)
    (hx : p.val = toricRealCylinderOrbitProjection x) :
    I.IsBoundaryPoint p ↔ x.2.val = -1 ∨ x.2.val = 1 := by
  by_cases hFree : toricRealCylinderSign x ≠ x
  · obtain ⟨U, hU, hX, hD⟩ := involution_exists_disjoint_open toricRealCylinderSign
      toricRealCylinderSign_continuous x hFree
    let e := chartAt H x
    let S : Opens X := ⟨U ∩ e.source, hU.inter e.open_source⟩
    let A : ToricRealCylinderFreeSheet :=
      ⟨S, e, inter_subset_right, hD.mono inter_subset_left (preimage_mono inter_subset_left),
        IsManifold.chart_mem_maximalAtlas x, ⟨x, hX, mem_chart_source H x⟩⟩
    have hS : x ∈ A.domain := A.center.property
    let c := toricRealCylinderPuncturedFreeChart A
    have hc : p ∈ c.source := (toricRealCylinderPuncturedFreeChart_source_iff A p).mpr ⟨x, hS, hx.symm⟩
    have he : x ∈ e.source := mem_chart_source H x
    have hEq : c p = e x := toricRealCylinderPuncturedFreeChart_apply A p x hS hx
    have hP := fourHalfSpace_isInteriorPoint_iff_of_mem_atlas c p
      (toricRealCylinderPuncturedFreeChart_mem_atlas A) hc
    have hX' := fourHalfSpace_isInteriorPoint_iff_of_mem_atlas e x (chart_mem_atlas H x) he
    rw [hEq, ← hX'] at hP
    rw [I.isBoundaryPoint_iff_not_isInteriorPoint, hP, ← I.isBoundaryPoint_iff_not_isInteriorPoint,
      toricRealCylinder_isBoundaryPoint_iff]
  · have hFix : toricRealCylinderSign x = x := not_ne_iff.mp hFree
    have ht := (toricRealCylinderSign_fixed_iff x).mp hFix |>.1
    have hI : I.IsInteriorPoint p := by
      obtain ⟨i, hi⟩ := toricRealCylinderPuncturedOrbitChart_cover p
      cases i with
      | inl A =>
        obtain ⟨y, hy, he⟩ := (toricRealCylinderPuncturedFreeChart_source_iff A p).mp hi
        have hOrbit : toricRealCylinderOrbitProjection x = toricRealCylinderOrbitProjection y := hx.symm.trans he.symm
        have hYX : y = x := by
          rcases (involutionOrbitMap_eq_iff toricRealCylinderSign toricRealCylinderSign_involutive _ _).mp hOrbit with h | h
          · exact h
          · exact h.trans hFix
        have hXS : x ∈ A.domain := hYX ▸ hy
        have hSig : x ∈ toricRealCylinderSign ⁻¹' (A.domain : Set X) := by
          change toricRealCylinderSign x ∈ A.domain
          rw [hFix]
          exact hXS
        exact (Set.disjoint_left.mp A.disjoint hXS hSig).elim
      | inr A =>
        let c := toricRealCylinderPuncturedOrbitChart (Sum.inr A)
        have hAtlas : c ∈ atlas H P := mem_range_self _
        apply (fourHalfSpace_isInteriorPoint_iff_of_mem_atlas c p hAtlas hi).mpr
        have hT : c p ∈ c.target := c.map_source hi
        have hRay : c p ∈ (rayHalfChart A).target :=
          (restrictedQuotientChart_inverse toricRealCylinderPuncturedOrbit puncturedOrbit_nonempty
            (rayHalfChart A) (fixedRayOpen A.tag) (c p) hT).1
        exact toricRealCylinderRayHalfChart_target_pos (normData A.tag) (fixedRayIndex_mem A.tag)
          A.chart A.center (c p) hRay
    rw [I.isBoundaryPoint_iff_not_isInteriorPoint, ht]
    simp [hI]

end

end Uniruledness.AbelianCover
