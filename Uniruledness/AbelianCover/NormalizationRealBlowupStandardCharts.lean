import Uniruledness.AbelianCover.NormalizationCylinderHalfSpaceModels

/-!
# Euclidean half-space models of the actual radial blow-up charts
-/

namespace Uniruledness.AbelianCover

open Set Function Filter Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev U := Fin 3 → ℝ
private abbrev B := ℝ × (U × U)
private abbrev X := NormalizationRealCylinderBlowup
private abbrev E := EuclideanSpace ℝ (Fin 7)
private abbrev H := EuclideanHalfSpace 7
private abbrev I := 𝓡∂ 7
private abbrev L := normalizationBlowupHalfSpaceLinearEquiv
private abbrev H0 := RealNormalBlowupHalfSpace

/-- The actual radial chart in the standard oriented Euclidean
half-space model. -/
def normalizationRealBlowupStandardChart (p : F) (i : Fin 4) : OpenPartialHomeomorph X H :=
  (normalizationRealBlowupChart p i).trans normalizationBlowupHalfSpaceHomeomorph.toOpenPartialHomeomorph

theorem normalizationRealBlowupStandardChart_source (p : F) (i : Fin 4) :
    (normalizationRealBlowupStandardChart p i).source = normalizationRealBlowupChartSource p i := by
  change (normalizationRealBlowupChart p i).source ∩ _ ⁻¹' (univ : Set H0) = _
  rw [preimage_univ, inter_univ]
  rfl

theorem normalizationRealBlowupStandardChart_apply (p : F) (i : Fin 4) (x : X) :
    I (normalizationRealBlowupStandardChart p i x) =
      L (normalizationRealBlowupPartialChart p i x).val := rfl

/-- The standard radial coordinate is zero on the exceptional part
and is strictly positive everywhere else in its chart. -/
theorem normalizationRealBlowupStandardChart_radius (p : F) (i : Fin 4) (x : X) :
    (I (normalizationRealBlowupStandardChart p i x)) 0 =
      (normalizationRealBlowupPartialChart p i x).val.1 := rfl

theorem normalizationRealBlowupStandardChart_inverse (p : F) (i : Fin 4) (w : E)
    (hw : w ∈ range I) (hT : I.symm w ∈ (normalizationRealBlowupStandardChart p i).target) :
    ∃ u : normalizationRealBlowupParamDomain p i, u.val = L.symm w ∧
      (normalizationRealBlowupStandardChart p i).symm (I.symm w) = normalizationRealBlowupParam p i u := by
  let v : H0 := normalizationBlowupHalfSpaceHomeomorph.symm (I.symm w)
  have h : v.val = L.symm w := by
    change L.symm (I (I.symm w)) = _
    rw [I.right_inv hw]
  have hv : v ∈ (normalizationRealBlowupPartialChart p i).target := hT.2
  exact ⟨⟨v.val, hv⟩, h, normalizationRealBlowupPartialChart_symm p i v hv⟩

/-- The actual transition is represented by the divided-normal smooth
ordinary extension conjugated by the real linear model. -/
theorem normalizationRealBlowupStandardChart_transition (p q : F) (i j : Fin 4) (w : E)
    (hw : w ∈ I.symm ⁻¹' ((normalizationRealBlowupStandardChart p i).symm.trans
      (normalizationRealBlowupStandardChart q j)).source ∩ range I) :
    (I ∘ (normalizationRealBlowupStandardChart p i).symm.trans
      (normalizationRealBlowupStandardChart q j) ∘ I.symm) w =
      L (realNormalBlowupTransition (normalizationRealCylinderTransition p q) i j (L.symm w)) ∧
      L.symm w ∈ normalizationRealBlowupTransitionDomain p q i j := by
  let c := normalizationRealBlowupStandardChart p i
  let d := normalizationRealBlowupStandardChart q j
  obtain ⟨u, hu, he⟩ := normalizationRealBlowupStandardChart_inverse p i w hw.2 hw.1.1
  have hS : c.symm (I.symm w) ∈ d.source := hw.1.2
  rw [normalizationRealBlowupStandardChart_source, he] at hS
  have hOverlap := (normalizationRealBlowupParam_mem_overlap_iff p q i j u).mp hS
  refine ⟨?_, hu ▸ hOverlap⟩
  change I (d (c.symm (I.symm w))) = _
  rw [normalizationRealBlowupStandardChart_apply, he, normalizationRealBlowupParam_chartChange p q i j u hOverlap, hu]

/-- Smoothness of every pair of actual radial charts. -/
theorem normalizationRealBlowupStandardChart_transition_contDiffOn (p q : F) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (I ∘ (normalizationRealBlowupStandardChart p i).symm.trans
      (normalizationRealBlowupStandardChart q j) ∘ I.symm)
      (I.symm ⁻¹' ((normalizationRealBlowupStandardChart p i).symm.trans
        (normalizationRealBlowupStandardChart q j)).source ∩ range I) := by
  intro w hw
  have h := normalizationRealBlowupStandardChart_transition p q i j w hw
  have hF := (normalizationRealBlowupTransition_contDiffOn p q i j).contDiffAt
    ((normalizationRealBlowupTransitionDomain_isOpen p q i j).mem_nhds h.2)
  have hAt : ContDiffAt ℝ ∞ (fun v : E =>
      L (realNormalBlowupTransition (normalizationRealCylinderTransition p q) i j (L.symm v))) w :=
    L.contDiff.comp_contDiffAt w (hF.comp w L.symm.contDiff.contDiffAt)
  exact hAt.contDiffWithinAt.congr (fun v hv => (normalizationRealBlowupStandardChart_transition p q i j v hv).1) h.1

end

end Uniruledness.AbelianCover
