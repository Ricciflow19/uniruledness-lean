import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic

/-! The cylinder over a closed unit disk retracts onto its bottom
and side wall. The radial projection is taken from above the top
of the cylinder, so this formula works with any norm. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set
open scoped unitInterval

noncomputable section

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev D := closedBall (0 : E) 1
private abbrev Cyl := I × D E

/-- The bottom and wall of the disk cylinder. -/
def diskCylinderBottomWall : Set (Cyl E) := {p | p.1.val = 0 ∨ ‖p.2.val‖ = 1}

/-- The bottom and wall form a closed subset. -/
theorem isClosed_diskCylinderBottomWall : IsClosed (diskCylinderBottomWall E) := by
  have ht : IsClosed {p : Cyl E | p.1.val = 0} :=
    isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const
  have hz : IsClosed {p : Cyl E | ‖p.2.val‖ = 1} :=
    isClosed_eq (continuous_subtype_val.comp continuous_snd).norm continuous_const
  exact ht.union hz

private def scaleDenominator (p : Cyl E) : ℝ :=
  max ((2 - p.1.val) / 2) ‖p.2.val‖

private theorem scaleDenominator_pos (p : Cyl E) : 0 < scaleDenominator E p := by
  exact (by linarith [p.1.property.2] : 0 < (2 - p.1.val) / 2).trans_le (le_max_left _ _)

private theorem scaleDenominator_le_one (p : Cyl E) : scaleDenominator E p ≤ 1 :=
  max_le (by linarith [p.1.property.1]) (mem_closedBall_zero_iff.mp p.2.property)

private def retractTime (p : Cyl E) : ℝ := 2 - (2 - p.1.val) / scaleDenominator E p
private def retractVector (p : Cyl E) : E := (scaleDenominator E p)⁻¹ • p.2.val

private theorem retractTime_mem (p : Cyl E) : retractTime E p ∈ Icc (0 : ℝ) 1 := by
  have hPos := scaleDenominator_pos E p
  have hUpper := scaleDenominator_le_one E p
  have hLower : (2 - p.1.val) / 2 ≤ scaleDenominator E p := le_max_left _ _
  constructor
  · change 0 ≤ 2 - (2 - p.1.val) / scaleDenominator E p
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hPos).mpr
    linarith
  · have h := (le_div_iff₀ hPos).mpr
      (mul_le_of_le_one_right (show 0 ≤ 2 - p.1.val by linarith [p.1.property.2]) hUpper)
    change 2 - (2 - p.1.val) / scaleDenominator E p ≤ 1
    linarith [p.1.property.2]

private theorem retractVector_norm (p : Cyl E) :
    ‖retractVector E p‖ = ‖p.2.val‖ / scaleDenominator E p := by
  rw [retractVector, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (scaleDenominator_pos E p))]
  ring

private theorem retractVector_mem (p : Cyl E) : retractVector E p ∈ closedBall (0 : E) 1 := by
  apply mem_closedBall_zero_iff.mpr
  rw [retractVector_norm]
  exact (div_le_one (scaleDenominator_pos E p)).mpr (le_max_right _ _)

private def retractionPoint (p : Cyl E) : Cyl E :=
  (⟨retractTime E p, retractTime_mem E p⟩, ⟨retractVector E p, retractVector_mem E p⟩)

private theorem retractionPoint_mem (p : Cyl E) : retractionPoint E p ∈ diskCylinderBottomWall E := by
  by_cases h : ‖p.2.val‖ ≤ (2 - p.1.val) / 2
  · left
    change retractTime E p = 0
    have hp : 2 - p.1.val ≠ 0 := by linarith [p.1.property.2]
    rw [retractTime, scaleDenominator, max_eq_left h]
    field_simp <;> ring
  · right
    change ‖retractVector E p‖ = 1
    rw [retractVector_norm, scaleDenominator, max_eq_right (le_of_not_ge h)]
    exact div_self ((by linarith [p.1.property.2] : 0 < (2 - p.1.val) / 2).trans (lt_of_not_ge h)).ne'

private theorem continuous_scaleDenominator : Continuous (scaleDenominator E) :=
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div_const _).max
    (continuous_subtype_val.comp continuous_snd).norm

/-- Radial retraction of the whole cylinder onto the bottom
together with the side wall. -/
def diskCylinderBoundaryRetraction : C(Cyl E, diskCylinderBottomWall E) :=
  ⟨fun p => ⟨retractionPoint E p, retractionPoint_mem E p⟩, by
    have ht : Continuous (retractTime E) := continuous_const.sub
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div
        (continuous_scaleDenominator E) (fun p => (scaleDenominator_pos E p).ne'))
    have hz : Continuous (retractVector E) :=
      ((continuous_scaleDenominator E).inv₀ (fun p => (scaleDenominator_pos E p).ne')).smul
        (continuous_subtype_val.comp continuous_snd)
    exact ((ht.subtype_mk _).prodMk (hz.subtype_mk _)).subtype_mk _⟩

/-- The radial retraction fixes every point of the bottom and wall. -/
@[simp]
theorem diskCylinderBoundaryRetraction_val_of_mem {p : Cyl E} (hp : p ∈ diskCylinderBottomWall E) :
    (diskCylinderBoundaryRetraction E p).val = p := by
  have hm : scaleDenominator E p = 1 := by
    rcases hp with h | h
    · have hNorm := mem_closedBall_zero_iff.mp p.2.property
      simp only [scaleDenominator, h, sub_zero, div_self (by norm_num : (2 : ℝ) ≠ 0)]
      exact max_eq_left hNorm
    · have hTime : (2 - p.1.val) / 2 ≤ 1 := by linarith [p.1.property.1]
      simp only [scaleDenominator, h, max_eq_right hTime]
  apply Prod.ext <;> apply Subtype.ext
  · change retractTime E p = p.1.val
    rw [retractTime, hm, div_one]
    ring
  · change retractVector E p = p.2.val
    rw [retractVector, hm, inv_one, one_smul]

private abbrev Sphere := sphere (0 : E) 1

/-- The unit sphere included as the boundary of the closed disk. -/
def sphereToClosedUnitDisk (z : Sphere E) : D E :=
  ⟨z.val, sphere_subset_closedBall z.property⟩

/-- A homotopy of the boundary of a disk extends to a homotopy
of the disk, starting at any given extension of the initial map. -/
theorem exists_disk_homotopy_extension {X : Type*} [TopologicalSpace X]
    (f : C(D E, X)) (h : C(I × Sphere E, X))
    (h₀ : ∀ z, h (0, z) = f (sphereToClosedUnitDisk E z)) :
    ∃ F : C(Cyl E, X), (∀ y, F (0, y) = f y) ∧
      ∀ t z, F (t, sphereToClosedUnitDisk E z) = h (t, z) := by
  classical
  let R := diskCylinderBottomWall E
  let B := {x : R | x.val.1.val = 0}
  let W := {x : R | ‖x.val.2.val‖ = 1}
  have hB : IsClosed B :=
    isClosed_eq (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)) continuous_const
  have hW : IsClosed W :=
    isClosed_eq ((continuous_subtype_val.comp continuous_snd).comp continuous_subtype_val).norm continuous_const
  have hCover : B ∪ W = univ := Set.eq_univ_of_forall fun x => x.property
  let wallPoint (x : W) : I × Sphere E :=
    (x.val.val.1, ⟨x.val.val.2.val, mem_sphere_zero_iff_norm.mpr x.property⟩)
  have hWall : Continuous wallPoint := by
    have ht : Continuous (fun x : W => x.val.val.1) := continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hx : Continuous (fun x : W => x.val.val.2.val) :=
      (continuous_subtype_val.comp continuous_snd).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact ht.prodMk (hx.subtype_mk _)
  let g (x : R) : X :=
    if hx : x ∈ W then h (wallPoint ⟨x, hx⟩) else f x.val.2
  have hBottom (x : R) (hx : x ∈ B) : g x = f x.val.2 := by
    by_cases hw : x ∈ W
    · rw [show g x = h (wallPoint ⟨x, hw⟩) from dite_eq_left hw]
      have ht : x.val.1 = 0 := Subtype.ext hx
      change h (x.val.1, ⟨x.val.2.val, mem_sphere_zero_iff_norm.mpr hw⟩) = _
      rw [ht, h₀]
      rfl
    · exact dite_eq_right hw
  have hgB : ContinuousOn g B :=
    (f.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr hBottom
  have hgW : ContinuousOn g W := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : (W.domRestrict g) = h ∘ wallPoint := by
      funext x
      exact dite_eq_left x.property
    rw [he]
    exact h.continuous.comp hWall
  have hg : Continuous g := continuousOn_univ.mp (hCover ▸ hgB.union_of_isClosed hgW hB hW)
  let G : C(R, X) := ⟨g, hg⟩
  let F : C(Cyl E, X) := G.comp (diskCylinderBoundaryRetraction E)
  refine ⟨F, ?_, ?_⟩
  · intro y
    let p : Cyl E := (0, y)
    have hp : p ∈ R := Or.inl rfl
    have he : diskCylinderBoundaryRetraction E p = (⟨p, hp⟩ : R) :=
      Subtype.ext (diskCylinderBoundaryRetraction_val_of_mem E hp)
    change g (diskCylinderBoundaryRetraction E p) = f y
    rw [he]
    exact hBottom _ rfl
  · intro t z
    let p : Cyl E := (t, sphereToClosedUnitDisk E z)
    have hNorm := mem_sphere_zero_iff_norm.mp z.property
    have hp : p ∈ R := Or.inr hNorm
    have he : diskCylinderBoundaryRetraction E p = (⟨p, hp⟩ : R) :=
      Subtype.ext (diskCylinderBoundaryRetraction_val_of_mem E hp)
    change g (diskCylinderBoundaryRetraction E p) = h (t, z)
    rw [he]
    exact dite_eq_left hNorm

end

end Uniruledness.AbelianCover
