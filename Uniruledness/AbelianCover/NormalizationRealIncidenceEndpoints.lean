import Uniruledness.AbelianCover.NormalizationRealIncidenceDeformation

/-!
# Compact real incidence deformation from the normalization to the toric base
-/

namespace Uniruledness.AbelianCover

open Set Topology AlgebraicGeometry Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

private abbrev R := ↥toricRealPoints
private abbrev Z := ↥normalizationComplexPoints
private abbrev F := ↥normalizationRealPoints
private abbrev P := ↥(realProjectivePoints (Fin 4))
private abbrev U := Fin 3 → ℝ
private abbrev B := Fin 4 → ℝ
private abbrev T := ↥(Set.Icc (0 : ℝ) 1)

local instance : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) := complexProjectivization_t2Space ToricHomogeneousIndex
local instance : T2Space (ℙ ℂ (Fin 4 → ℂ)) := complexProjectivization_t2Space (Fin 4)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 8000000 in
/-- The zero endpoint of the compact deformation is the actual real normalization. -/
def normalizationRealIncidenceZeroHomeomorph : F ≃ₜ normalizationRealIncidenceEndpoint ⟨0, by simp⟩ := by
  let f (q : F) : normalizationRealIncidenceEndpoint ⟨0, by simp⟩ := by
    have hFix : normalizationComplexConjugation q.val = q.val := q.property
    let y : R := ⟨normalizationComplexProjection q.val, by
      change toricComplexConjugation (normalizationComplexProjection q.val) = normalizationComplexProjection q.val
      rw [← normalizationComplexConjugation_projection, hFix]⟩
    let r : P := ⟨q.val.val.2, by
      change complexProjectiveConjugation q.val.val.2 = q.val.val.2
      rw [← normalizationComplexConjugation_radicals, hFix]⟩
    exact ⟨(y, r), (normalizationRealIncidence_zero_iff y r).mp q.val.property⟩
  let g (p : normalizationRealIncidenceEndpoint ⟨0, by simp⟩) : F := by
    let q : Z := ⟨(p.val.1.val.val, p.val.2.val), (normalizationRealIncidence_zero_iff p.val.1 p.val.2).mpr p.property⟩
    refine ⟨q, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · change (toricComplexConjugation p.val.1.val).val = p.val.1.val.val
      exact congrArg Subtype.val p.val.1.property
    · exact p.val.2.property
  have hLeft : Function.LeftInverse g f := fun q => Subtype.ext (Subtype.ext (Prod.ext rfl rfl))
  have hRight : Function.RightInverse g f := fun p => Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
  let e : F ≃ normalizationRealIncidenceEndpoint ⟨0, by simp⟩ := ⟨f, g, hLeft, hRight⟩
  have hf : Continuous f := by
    have hP : Continuous (fun q : F => (f q).val.1) :=
      (normalizationComplexProjection_continuous.comp continuous_subtype_val).subtype_mk _
    have hR : Continuous (fun q : F => (f q).val.2) :=
      ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
    exact (hP.prodMk hR).subtype_mk _
  exact Continuous.homeoOfEquivCompactToT2 (f := e) hf

set_option maxHeartbeats 8000000 in
/-- The one endpoint is the graph of the real branch map and is homeomorphic to the real toric base. -/
def normalizationRealIncidenceOneHomeomorph : R ≃ₜ normalizationRealIncidenceEndpoint ⟨1, by simp⟩ := by
  let f (y : R) : normalizationRealIncidenceEndpoint ⟨1, by simp⟩ :=
    ⟨(y, toricRealBranchProjectiveMap y), realProjectiveCubicMap_one _⟩
  let g (p : normalizationRealIncidenceEndpoint ⟨1, by simp⟩) := p.val.1
  have h : Function.RightInverse g f := by
    intro p
    have hP := p.property
    change realProjectiveCubicMap ⟨1, by simp⟩ p.val.2 = toricRealBranchProjectiveMap p.val.1 at hP
    rw [realProjectiveCubicMap_one] at hP
    exact Subtype.ext (Prod.ext rfl hP.symm)
  exact ⟨⟨f, g, fun _ => rfl, h⟩,
    (continuous_id.prodMk toricRealBranchProjectiveMap_continuous).subtype_mk _,
    continuous_fst.comp continuous_subtype_val⟩

end

end Uniruledness.AbelianCover
