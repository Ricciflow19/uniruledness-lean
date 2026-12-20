import Uniruledness.AbelianCover.RealProjectiveFixedPoints
import Uniruledness.AbelianCover.RealProjectiveCubicDeformation

/-!
# The deformation on ordinary real projective points
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology Uniruledness.AppendixA
open scoped Topology LinearAlgebra.Projectivization

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

local notation "R" => (I → ℝ)
local notation "P" => (realProjectivePoints I)
private abbrev J (i : I) := {j : I // j ≠ i}
private abbrev parameter := Set.Icc (0 : ℝ) 1

/-- The real affine coordinate chart of a real projective point with nonzero pivot. -/
def realProjectiveCoordinateChart (i : I) : OpenPartialHomeomorph P (J i → ℝ) := by
  let E := (complexProjectiveCoordinateMap_isOpenEmbedding i).toOpenPartialHomeomorph (complexProjectiveCoordinateMap i)
  let S : Set P := Subtype.val ⁻¹' E.target
  let f (q : P) (j : J i) := (E.symm q.val j).re
  let g := realProjectiveCoordinateMap i
  have hRange : E.target = range (complexProjectiveCoordinateMap i) :=
    (complexProjectiveCoordinateMap_isOpenEmbedding i).toOpenPartialHomeomorph_target _
  have hRep (q : P) (hq : q ∈ S) : (fun k => (f q k : ℂ)) = E.symm q.val := by
    have h := E.right_inv hq
    change complexProjectiveCoordinateMap i (E.symm q.val) = q.val at h
    have hFix : complexProjectiveConjugation (complexProjectiveCoordinateMap i (E.symm q.val)) =
        complexProjectiveCoordinateMap i (E.symm q.val) := by rw [h]; exact q.property
    rw [complexProjectiveConjugation_coordinate] at hFix
    have hZ := (complexProjectiveCoordinateMap_isOpenEmbedding i).injective hFix
    exact funext fun k => Complex.conj_eq_iff_re.mp (congrFun hZ k)
  have hf (q : P) (hq : q ∈ S) : (g (f q)).val = q.val := by
    rw [realProjectiveCoordinateMap_coe, hRep q hq]
    exact E.right_inv hq
  refine
    { toFun := f
      invFun := g
      source := S
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := ?_
      left_inv' := fun q hq => Subtype.ext (hf q hq)
      right_inv' := ?_
      open_source := E.open_target.preimage continuous_subtype_val
      open_target := isOpen_univ
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · intro z _
    change (g z).val ∈ E.target
    rw [hRange, realProjectiveCoordinateMap_coe]
    exact mem_range_self _
  · intro z _
    funext k
    change (E.symm (g z).val k).re = z k
    rw [realProjectiveCoordinateMap_coe]
    have hInv : E.symm (complexProjectiveCoordinateMap i (fun k => (z k : ℂ))) = (fun k => (z k : ℂ)) :=
      (complexProjectiveCoordinateMap_isOpenEmbedding i).toOpenPartialHomeomorph_left_inv _
    rw [hInv]
    exact Complex.ofReal_re _
  · have hC : ContinuousOn (fun q : P => E.symm q.val) S :=
      E.symm.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hq => hq)
    exact continuousOn_pi.mpr fun k => Complex.continuous_re.comp_continuousOn ((continuous_apply k).comp_continuousOn hC)
  · have hC : Continuous (fun z : J i → ℝ => realProjectiveChartVector i z) := by
      apply continuous_pi
      intro k
      by_cases hk : k = i
      · simpa [realProjectiveChartVector, hk] using (continuous_const : Continuous fun _ : J i → ℝ => (1 : ℝ))
      · simpa [realProjectiveChartVector, hk] using (continuous_apply (⟨k, hk⟩ : J i) : Continuous fun z : J i → ℝ => z ⟨k, hk⟩)
    exact (continuous_realProjectivePoint _ hC (realProjectiveChartVector_ne_zero i)).continuousOn

@[simp] theorem realProjectiveCoordinateChart_symm (i : I) (z : J i → ℝ) :
    (realProjectiveCoordinateChart i).symm z = realProjectiveCoordinateMap i z := rfl

@[simp] theorem realProjectiveCoordinateChart_target (i : I) :
    (realProjectiveCoordinateChart i).target = univ := rfl

theorem realProjectiveCoordinateChart_cover (q : P) : ∃ i, q ∈ (realProjectiveCoordinateChart i).source := by
  obtain ⟨i, z, hz⟩ := realProjectiveCoordinateMap_exists q
  refine ⟨i, ?_⟩
  rw [← hz, ← realProjectiveCoordinateChart_symm]
  exact (realProjectiveCoordinateChart i).map_target (by simp)

omit [Fintype I] in
/-- Normalizing a representative at a nonzero homogeneous coordinate gives the corresponding affine real chart. -/
theorem realProjectivePoint_normalize (x : R) (hx : x ≠ 0) (i : I) (hi : x i ≠ 0) :
    realProjectivePoint x hx = realProjectiveCoordinateMap i (fun j => x j.val / x i) := by
  unfold realProjectiveCoordinateMap
  apply (realProjectivePoint_eq_iff _ _ _ _).mpr
  refine ⟨x i, funext fun k => ?_⟩
  by_cases hk : k = i
  · subst k
    simp [realProjectiveChartVector]
  · change x i * realProjectiveChartVector i (fun j => x j.val / x i) k = x k
    rw [realProjectiveChartVector, dite_eq_right hk]
    exact mul_div_cancel₀ _ hi

/-- The homogeneous cubic interpolation defines an actual map on the compact real projective space. -/
def realProjectiveCubicMap (t : parameter) (q : P) : P :=
  realProjectivePoint (realHomogeneousCubicDeformation t.val (realProjectivePointRep q))
    (realHomogeneousCubicDeformation_ne_zero t.val t.property _ (realProjectivePointRep_ne_zero q))

/-- Any real homogeneous representative gives the same deformed point. -/
theorem realProjectiveCubicMap_rep (t : parameter) (x : R) (hx : x ≠ 0) :
    realProjectiveCubicMap t (realProjectivePoint x hx) =
      realProjectivePoint (realHomogeneousCubicDeformation t.val x)
        (realHomogeneousCubicDeformation_ne_zero t.val t.property x hx) := by
  let q := realProjectivePoint x hx
  obtain ⟨a, ha⟩ := (realProjectivePoint_eq_iff _ _ _ _).mp (realProjectivePointRep_mk q)
  unfold realProjectiveCubicMap
  apply (realProjectivePoint_eq_iff _ _ _ _).mpr
  refine ⟨a ^ 3, ?_⟩
  change a ^ 3 • realHomogeneousCubicDeformation t.val x = realHomogeneousCubicDeformation t.val (realProjectivePointRep q)
  rw [← ha, realHomogeneousCubicDeformation_smul]

set_option maxHeartbeats 4000000 in
/-- The deformation is continuous jointly on the closed parameter interval and projective space. -/
theorem realProjectiveCubicMap_continuous : Continuous (fun p : parameter × P => realProjectiveCubicMap p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, q⟩
  obtain ⟨i, hQ⟩ := realProjectiveCoordinateChart_cover q
  let E := realProjectiveCoordinateChart i
  let H (p : parameter × (J i → ℝ)) :=
    realProjectivePoint (realHomogeneousCubicDeformation p.1.val (realProjectiveChartVector i p.2))
      (realHomogeneousCubicDeformation_ne_zero p.1.val p.1.property _ (realProjectiveChartVector_ne_zero i p.2))
  have hC : Continuous (fun z : J i → ℝ => realProjectiveChartVector i z) := by
    apply continuous_pi
    intro k
    by_cases hk : k = i
    · simpa [realProjectiveChartVector, hk] using (continuous_const : Continuous fun _ : J i → ℝ => (1 : ℝ))
    · simpa [realProjectiveChartVector, hk] using (continuous_apply (⟨k, hk⟩ : J i) : Continuous fun z : J i → ℝ => z ⟨k, hk⟩)
  have hF : Continuous (fun p : parameter × (J i → ℝ) =>
      realHomogeneousCubicDeformation p.1.val (realProjectiveChartVector i p.2)) :=
    realHomogeneousCubicDeformation_contDiff.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (hC.comp continuous_snd))
  have hH : Continuous H := continuous_realProjectivePoint _ hF _
  have hCont : ContinuousAt (fun p : parameter × P => H (p.1, E p.2)) (t, q) :=
    hH.continuousAt.comp (continuous_fst.continuousAt.prodMk ((E.continuousAt hQ).comp continuous_snd.continuousAt))
  apply hCont.congr
  filter_upwards [continuous_snd.continuousAt.eventually (E.open_source.eventually_mem hQ)] with p hp
  have he : realProjectiveCoordinateMap i (E p.2) = p.2 := E.left_inv hp
  change H (p.1, E p.2) = realProjectiveCubicMap p.1 p.2
  have hEq := realProjectiveCubicMap_rep p.1 (realProjectiveChartVector i (E p.2)) (realProjectiveChartVector_ne_zero i (E p.2))
  change realProjectiveCubicMap p.1 (realProjectiveCoordinateMap i (E p.2)) = H (p.1, E p.2) at hEq
  rw [he] at hEq
  exact hEq.symm

/-- At parameter one, the actual projective deformation is the identity. -/
@[simp] theorem realProjectiveCubicMap_one (q : P) :
    realProjectiveCubicMap ⟨1, by simp⟩ q = q := by
  let x := realProjectivePointRep q
  have hx := realProjectivePointRep_ne_zero q
  unfold realProjectiveCubicMap
  apply Eq.trans _ (realProjectivePointRep_mk q)
  exact (realProjectivePoint_eq_iff _ _ _ _).mpr ⟨realHomogeneousNormSq x, by
    exact (realHomogeneousCubicDeformation_one x).symm⟩

/-- At parameter zero, the actual projective map raises all the homogeneous coordinates to their cubes. -/
theorem realProjectiveCubicMap_zero_rep (x : R) (hx : x ≠ 0) :
    realProjectiveCubicMap ⟨0, by simp⟩ (realProjectivePoint x hx) =
      realProjectivePoint (fun i => x i ^ 3) (by
        intro h
        apply hx
        funext i
        by_contra hNZ
        exact pow_ne_zero 3 hNZ (congrFun h i)) := by
  have h := realProjectiveCubicMap_rep ⟨0, by simp⟩ x hx
  exact h.trans ((realProjectivePoint_eq_iff _ _ _ _).mpr ⟨1, by rw [one_smul, realHomogeneousCubicDeformation_zero]⟩)

end

end Uniruledness.AbelianCover
