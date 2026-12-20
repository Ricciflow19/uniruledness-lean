import Uniruledness.AbelianCover.RealProjectiveCubicAffineDerivative
import Uniruledness.AbelianCover.RealIncidenceBaseChartTransitions

/-!
# Real projective action in arbitrary finite-dimensional homogeneous coordinates
-/

namespace Uniruledness.AbelianCover

open Set Filter Function Topology Uniruledness.AppendixA
open scoped ContDiff Topology

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private abbrev V (I : Type) := I → ℝ
private abbrev P (I : Type) := ↥(realProjectivePoints I)
private abbrev C (i : I) := {j : I // j ≠ i} → ℝ

/-- A real homogeneous vector belongs to a pivot chart exactly when its
pivot coordinate is nonzero. -/
theorem realProjectivePoint_mem_coordinateChart_iff (x : V I) (hx : x ≠ 0) (i : I) :
    realProjectivePoint x hx ∈ (realProjectiveCoordinateChart i).source ↔ x i ≠ 0 := by
  constructor
  · intro h
    let z := realProjectiveCoordinateChart i (realProjectivePoint x hx)
    have he : realProjectiveCoordinateMap i z = realProjectivePoint x hx :=
      (realProjectiveCoordinateChart i).left_inv h
    obtain ⟨a, ha⟩ := (realProjectivePoint_eq_iff _ _ hx (realProjectiveChartVector_ne_zero i z)).mp he.symm
    have hae : a = x i := by
      have h' := congrFun ha i
      change a * realProjectiveChartVector i z i = x i at h'
      simpa using h'
    intro hz
    rw [hae, hz, zero_smul] at ha
    exact hx ha.symm
  · intro h
    rw [realProjectivePoint_normalize x hx i h, ← realProjectiveCoordinateChart_symm]
    exact (realProjectiveCoordinateChart i).map_target (by simp)

/-- The ordinary normalized affine coordinates are the corresponding ratios. -/
theorem realProjectivePoint_coordinateChart_apply (x : V I) (hx : x ≠ 0) (i : I) (hi : x i ≠ 0) :
    realProjectiveCoordinateChart i (realProjectivePoint x hx) = fun j => x j.val / x i := by
  rw [realProjectivePoint_normalize x hx i hi, ← realProjectiveCoordinateChart_symm]
  exact (realProjectiveCoordinateChart i).right_inv (by simp)

/-- The projective action of any invertible real homogeneous linear map,
defined on the actual inherited real projective space. -/
def realProjectiveLinearAction (L : V I →L[ℝ] V I) (hL : Injective L) (q : P I) : P I :=
  realProjectivePoint (L (realProjectivePointRep q))
    (fun h => realProjectivePointRep_ne_zero q (hL (h.trans (map_zero L).symm)))

/-- Its action on any nonzero homogeneous representative is exactly
the ordinary linear action before projectivization. -/
theorem realProjectiveLinearAction_rep (L : V I →L[ℝ] V I) (hL : Injective L)
    (x : V I) (hx : x ≠ 0) :
    realProjectiveLinearAction L hL (realProjectivePoint x hx) =
      realProjectivePoint (L x) (fun h => hx (hL (h.trans (map_zero L).symm))) := by
  let q := realProjectivePoint x hx
  let z := realProjectivePointRep q
  have he : realProjectivePoint z (realProjectivePointRep_ne_zero q) = realProjectivePoint x hx :=
    realProjectivePointRep_mk q
  obtain ⟨a, ha⟩ := (realProjectivePoint_eq_iff _ _ _ _).mp he
  apply (realProjectivePoint_eq_iff _ _ _ _).mpr
  exact ⟨a, (map_smul L a x).symm.trans (congrArg L ha)⟩

theorem realProjectiveLinearAction_id (q : P I) :
    realProjectiveLinearAction (ContinuousLinearMap.id ℝ (V I)) injective_id q = q :=
  realProjectivePointRep_mk q

theorem realProjectiveLinearAction_comp (L K : V I →L[ℝ] V I)
    (hL : Injective L) (hK : Injective K) (q : P I) :
    realProjectiveLinearAction (L.comp K) (hL.comp hK) q =
      realProjectiveLinearAction L hL (realProjectiveLinearAction K hK q) := by
  obtain ⟨x, hx, rfl⟩ := realProjectivePoint_exists_rep q
  rw [realProjectiveLinearAction_rep K hK, realProjectiveLinearAction_rep L hL]
  exact realProjectiveLinearAction_rep (L.comp K) (hL.comp hK) x hx

/-- The affine homogeneous lift of a real projective chart is smooth. -/
theorem realProjectiveChartVector_contDiff_joint (i : I) :
    ContDiff ℝ ∞ (realProjectiveChartVector i) := by
  apply contDiff_pi.mpr
  intro k
  by_cases hk : k = i
  · simpa [realProjectiveChartVector, hk] using (contDiff_const : ContDiff ℝ ∞ (fun _ : C i => (1 : ℝ)))
  · have hC : ContDiff ℝ ∞ (fun z : C i => z ⟨k, hk⟩) :=
      (ContinuousLinearMap.proj (⟨k, hk⟩ : {j : I // j ≠ i}) : C i →L[ℝ] ℝ).contDiff
    simpa only [realProjectiveChartVector, dif_neg hk] using hC

/-- For a continuous family of injective linear maps, the induced
action on the actual real projective space is jointly continuous. -/
theorem realProjectiveLinearAction_family_continuous {X : Type*} [TopologicalSpace X]
    (L : X → V I →L[ℝ] V I) (hL : ∀ x, Injective (L x)) (hC : Continuous L) :
    Continuous (fun p : X × P I => realProjectiveLinearAction (L p.1) (hL p.1) p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨i, hi⟩ := realProjectiveCoordinateChart_cover p.2
  let c := realProjectiveCoordinateChart i
  let S : Set (X × P I) := Prod.snd ⁻¹' c.source
  have hS : IsOpen S := c.open_source.preimage continuous_snd
  have hp : p ∈ S := hi
  let A (w : S) := L w.val.1 (realProjectiveChartVector i (c w.val.2))
  have hC' : Continuous (fun w : S => c w.val.2) := by
    apply continuousOn_univ.mp
    exact c.continuousOn.comp (continuous_snd.comp continuous_subtype_val).continuousOn (fun w _ => w.property)
  have hAS : Continuous A :=
    (hC.comp (continuous_fst.comp continuous_subtype_val)).clm_apply
      ((realProjectiveChartVector_contDiff_joint i).continuous.comp hC')
  have hANZ (w : S) : A w ≠ 0 := fun h =>
    realProjectiveChartVector_ne_zero i _ (hL w.val.1 (h.trans (map_zero (L w.val.1)).symm))
  have hRep (w : S) : realProjectiveLinearAction (L w.val.1) (hL w.val.1) w.val.2 =
      realProjectivePoint (A w) (hANZ w) := by
    have hw : c.symm (c w.val.2) = w.val.2 := c.left_inv w.property
    have hw' : realProjectivePoint (realProjectiveChartVector i (c w.val.2))
        (realProjectiveChartVector_ne_zero i _) = w.val.2 := hw
    rw [← hw']
    exact realProjectiveLinearAction_rep _ _ _ _
  have hR : Continuous (fun w : S => realProjectiveLinearAction (L w.val.1) (hL w.val.1) w.val.2) :=
    (continuous_realProjectivePoint A hAS hANZ).congr (fun w => (hRep w).symm)
  exact (continuousOn_iff_continuous_restrict.mpr hR).continuousAt (hS.mem_nhds hp)

/-- The affine coordinate formula of a varying linear projective action. -/
def realProjectiveLinearActionCoordinates (i j : I) (L : V I →L[ℝ] V I) (z : C i) : C j :=
  fun k => L (realProjectiveChartVector i z) k.val / L (realProjectiveChartVector i z) j

theorem realProjectiveLinearActionCoordinates_contDiffAt (i j : I) (L : V I →L[ℝ] V I) (z : C i)
    (hj : L (realProjectiveChartVector i z) j ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : (V I →L[ℝ] V I) × C i => realProjectiveLinearActionCoordinates i j p.1 p.2) (L, z) := by
  let f (p : (V I →L[ℝ] V I) × C i) := p.1 (realProjectiveChartVector i p.2)
  have hF : ContDiff ℝ ∞ f := contDiff_fst.clm_apply ((realProjectiveChartVector_contDiff_joint i).comp contDiff_snd)
  apply contDiffAt_pi.mpr
  intro k
  have hC (l : I) : ContDiffAt ℝ ∞ (fun p : (V I →L[ℝ] V I) × C i => f p l) (L, z) :=
    ((ContinuousLinearMap.proj l : V I →L[ℝ] ℝ).contDiff.comp hF).contDiffAt
  exact (hC k.val).div (hC j) hj

theorem realProjectiveLinearAction_mem_chart_iff (i j : I) (L : V I →L[ℝ] V I)
    (hL : Injective L) (z : C i) :
    realProjectiveLinearAction L hL (realProjectiveCoordinateMap i z) ∈
      (realProjectiveCoordinateChart j).source ↔ L (realProjectiveChartVector i z) j ≠ 0 := by
  rw [realProjectiveCoordinateMap, realProjectiveLinearAction_rep, realProjectivePoint_mem_coordinateChart_iff]

theorem realProjectiveLinearAction_chart_apply (i j : I) (L : V I →L[ℝ] V I)
    (hL : Injective L) (z : C i) (hj : L (realProjectiveChartVector i z) j ≠ 0) :
    realProjectiveCoordinateChart j (realProjectiveLinearAction L hL (realProjectiveCoordinateMap i z)) =
      realProjectiveLinearActionCoordinates i j L z := by
  rw [realProjectiveCoordinateMap, realProjectiveLinearAction_rep, realProjectivePoint_coordinateChart_apply _ _ j hj]
  rfl

end

end Uniruledness.AbelianCover
