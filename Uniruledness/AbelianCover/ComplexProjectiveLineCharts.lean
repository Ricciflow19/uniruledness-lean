import Uniruledness.AppendixA.ComplexProjectiveAnalyticTransitions
import Uniruledness.AppendixA.ComplexProjectiveCompactness

/-!
# The two ordinary complex affine charts of the actual projective line
-/

namespace Uniruledness.AbelianCover

open Set Function Topology Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

/-- The ordinary complex projective line. -/
abbrev ComplexProjectiveLine := ℙ ℂ (Fin 2 → ℂ)

private abbrev J (d : Fin 2) := {j : Fin 2 // j ≠ d}

private def otherPivot (d : Fin 2) : Fin 2 := if d = 0 then 1 else 0

private theorem otherPivot_ne (d : Fin 2) : otherPivot d ≠ d := by
  fin_cases d <;> decide

private theorem otherPivot_eq (d : Fin 2) (j : J d) : j.val = otherPivot d := by
  obtain ⟨j, h⟩ := j
  fin_cases d <;> fin_cases j <;> simp [otherPivot] at h ⊢

private def lineCoordinateHomeomorph (d : Fin 2) : ℂ ≃ₜ (J d → ℂ) where
  toFun := fun z _ => z
  invFun := fun z => z ⟨otherPivot d, otherPivot_ne d⟩
  left_inv := fun _ => rfl
  right_inv := fun z => by
    funext j
    have h : j = ⟨otherPivot d, otherPivot_ne d⟩ := Subtype.ext (otherPivot_eq d j)
    exact congrArg z h.symm
  continuous_toFun := continuous_pi (fun _ => continuous_id)
  continuous_invFun := continuous_apply _

/-- A normalized affine projective-line coordinate with its chosen pivot equal to one. -/
def complexProjectiveLineMap (d : Fin 2) (z : ℂ) : ComplexProjectiveLine :=
  complexProjectiveCoordinateMap d (fun _ => z)

theorem complexProjectiveLineMap_isOpenEmbedding (d : Fin 2) :
    IsOpenEmbedding (complexProjectiveLineMap d) :=
  (complexProjectiveCoordinateMap_isOpenEmbedding d).comp (lineCoordinateHomeomorph d).isOpenEmbedding

/-- The open affine chart with normalized pivot in the actual projective line. -/
def complexProjectiveLineChart (d : Fin 2) : OpenPartialHomeomorph ComplexProjectiveLine ℂ :=
  ((complexProjectiveLineMap_isOpenEmbedding d).toOpenPartialHomeomorph (complexProjectiveLineMap d)).symm

@[simp] theorem complexProjectiveLineChart_target (d : Fin 2) :
    (complexProjectiveLineChart d).target = univ :=
  (complexProjectiveLineMap_isOpenEmbedding d).toOpenPartialHomeomorph_source _

@[simp] theorem complexProjectiveLineChart_source (d : Fin 2) :
    (complexProjectiveLineChart d).source = range (complexProjectiveLineMap d) :=
  (complexProjectiveLineMap_isOpenEmbedding d).toOpenPartialHomeomorph_target _

@[simp] theorem complexProjectiveLineChart_symm (d : Fin 2) (z : ℂ) :
    (complexProjectiveLineChart d).symm z = complexProjectiveLineMap d z := rfl

theorem complexProjectiveLineChart_apply_map (d : Fin 2) (z : ℂ) :
    complexProjectiveLineChart d (complexProjectiveLineMap d z) = z :=
  (complexProjectiveLineChart d).right_inv (by simp)

theorem complexProjectiveLineChart_cover (p : ComplexProjectiveLine) :
    ∃ d : Fin 2, p ∈ (complexProjectiveLineChart d).source := by
  obtain ⟨d, z, hz⟩ := complexProjectiveCoordinateMap_exists p
  let u := z ⟨otherPivot d, otherPivot_ne d⟩
  have hZ : (fun _ : J d => u) = z := (lineCoordinateHomeomorph d).apply_symm_apply z
  refine ⟨d, ?_⟩
  rw [complexProjectiveLineChart_source]
  exact ⟨u, by unfold complexProjectiveLineMap; rw [hZ]; exact hz⟩

/-- A point of either affine line chart lies in the opposite pivot chart
exactly when its affine coordinate is nonzero. -/
theorem complexProjectiveLineMap_mem_other_chart_iff (i j : Fin 2) (hij : i ≠ j) (z : ℂ) :
    complexProjectiveLineMap i z ∈ (complexProjectiveLineChart j).source ↔ z ≠ 0 := by
  have hRange (d : Fin 2) : range (complexProjectiveLineMap d) = range (complexProjectiveCoordinateMap d) := by
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨fun _ => u, rfl⟩
    · rintro ⟨u, rfl⟩
      let w := (lineCoordinateHomeomorph d).symm u
      exact ⟨w, congrArg (complexProjectiveCoordinateMap d) ((lineCoordinateHomeomorph d).apply_symm_apply u)⟩
  rw [complexProjectiveLineChart_source, hRange]
  change complexProjectiveCoordinateMap i (fun _ => z) ∈ range (complexProjectiveCoordinateMap j) ↔ _
  rw [complexProjectiveCoordinateMap_mem_range_iff]
  simp [complexProjectiveChartVector, hij.symm]

/-- The change to the opposite projective pivot is exactly complex inversion. -/
theorem complexProjectiveLineMap_change (i j : Fin 2) (hij : i ≠ j) (z : ℂ) (hz : z ≠ 0) :
    complexProjectiveLineMap j z⁻¹ = complexProjectiveLineMap i z := by
  have hNZ : complexProjectiveChartVector i (fun _ => z) j ≠ 0 := by
    simp [complexProjectiveChartVector, hij.symm, hz]
  have h := complexProjectiveCoordinateMap_change i j (fun _ => z) hNZ
  have hT : complexProjectiveCoordinateTransition i j (fun _ => z) = (fun _ => z⁻¹) := by
    funext k
    have hk : k.val = i := by
      have hki := otherPivot_eq j k
      have hI : i = otherPivot j := otherPivot_eq j ⟨i, hij⟩
      exact hki.trans hI.symm
    simp [complexProjectiveCoordinateTransition, complexProjectiveChartVector, hk, hij.symm]
  rw [hT] at h
  exact h

theorem complexProjectiveLineChart_transition_formula (i j : Fin 2) (hij : i ≠ j) (z : ℂ) (hz : z ≠ 0) :
    complexProjectiveLineChart j (complexProjectiveLineMap i z) = z⁻¹ := by
  rw [← complexProjectiveLineMap_change i j hij z hz, complexProjectiveLineChart_apply_map]

end

end Uniruledness.AbelianCover
