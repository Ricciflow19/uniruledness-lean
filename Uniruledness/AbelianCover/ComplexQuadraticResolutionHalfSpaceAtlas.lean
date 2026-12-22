import Uniruledness.AbelianCover.ComplexQuadraticConeResolution
import Uniruledness.AbelianCover.FourDimensionalInteriorHalfSpaceChart
import Uniruledness.AbelianCover.RestrictedQuotientChartTransitions
import Uniruledness.AbelianCover.ToricRealCylinderResolvedTopology

/-!
# The quadratic resolution as a boundaryless interior-model piece of the real four-manifold
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Z := ℂ × ℂ
private abbrev V := (Fin 2 → ℝ) × ℂ
private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev H := EuclideanHalfSpace 4
private abbrev I := 𝓡∂ 4
private abbrev X := ↥complexQuadraticResolution
private abbrev N := ↥(toricRealCylinderResolutionOpen (1 / 4 : ℝ))

/-- The ordinary real-linear identification of the complex resolution model
with the real two-plane times complex line interior model. -/
def complexQuadraticHalfModelLinearEquiv : Z ≃L[ℝ] V :=
  (show Z ≃ₗ[ℝ] V from
    { toFun := fun z => (![z.1.re, z.1.im], z.2)
      invFun := fun v => (Complex.equivRealProdCLM.symm (v.1 0, v.1 1), v.2)
      left_inv := fun z => by
        apply Prod.ext
        · apply Complex.ext <;> rfl
        · rfl
      right_inv := fun v => by
        apply Prod.ext
        · funext j
          fin_cases j <;> rfl
        · rfl
      map_add' := fun z w => by
        apply Prod.ext
        · funext j
          fin_cases j <;> rfl
        · rfl
      map_smul' := fun a z => by
        apply Prod.ext
        · funext j
          fin_cases j
          · change (a • z.1).re = a • z.1.re
            exact Complex.reCLM.map_smul a z.1
          · change (a • z.1).im = a • z.1.im
            exact Complex.imCLM.map_smul a z.1
        · rfl }).toContinuousLinearEquiv

/-- The global interior-model chart for the complex two-space resolution coordinates. -/
def complexQuadraticHalfModelChart : OpenPartialHomeomorph Z H :=
  complexQuadraticHalfModelLinearEquiv.toHomeomorph.toOpenPartialHomeomorph.trans fourInteriorHalfSpaceChart

theorem complexQuadraticHalfModelChart_source : complexQuadraticHalfModelChart.source = univ := by
  rw [complexQuadraticHalfModelChart, OpenPartialHomeomorph.trans_source, fourInteriorHalfSpaceChart_source,
    preimage_univ, inter_univ]
  rfl

theorem complexQuadraticHalfModelChart_model_apply (z : Z) :
    I (complexQuadraticHalfModelChart z) = fourInteriorAmbient (complexQuadraticHalfModelLinearEquiv z) := rfl

theorem complexQuadraticHalfModelChart_inverse_ambient (w : E) (hw : w ∈ range I) :
    complexQuadraticHalfModelChart.symm (I.symm w) =
      complexQuadraticHalfModelLinearEquiv.symm (fourInteriorAmbientInverse w) := by
  change complexQuadraticHalfModelLinearEquiv.symm (fourInteriorHalfSpaceChart.symm (I.symm w)) = _
  rw [fourInteriorHalfSpaceChart_inverse_ambient w hw]

/-- The resolution chart corresponding to one affine projective pivot,
written in the interior of the standard four-dimensional half-space. -/
def complexQuadraticResolutionHalfChart (d : Fin 2) : OpenPartialHomeomorph X H :=
  (complexQuadraticResolutionChart d).trans complexQuadraticHalfModelChart

theorem complexQuadraticResolutionHalfChart_source (d : Fin 2) :
    (complexQuadraticResolutionHalfChart d).source = (complexQuadraticResolutionChart d).source := by
  rw [complexQuadraticResolutionHalfChart, OpenPartialHomeomorph.trans_source, complexQuadraticHalfModelChart_source,
    preimage_univ, inter_univ]

private theorem resolutionChart_transition_contDiffAt (i j : Fin 2) (z : Z)
    (hz : (complexQuadraticResolutionChart i).symm z ∈ (complexQuadraticResolutionChart j).source) :
    ContDiffAt ℝ ∞ (fun w => complexQuadraticResolutionChart j ((complexQuadraticResolutionChart i).symm w)) z := by
  by_cases h : i = j
  · subst j
    have he : (fun w => complexQuadraticResolutionChart i ((complexQuadraticResolutionChart i).symm w)) = id :=
      funext (fun w => (complexQuadraticResolutionChart i).right_inv (by simp))
    rw [he]
    exact contDiffAt_id
  · have hB : complexProjectiveLineMap i z.1 ∈ (complexProjectiveLineChart j).source := hz
    have hNZ := (complexProjectiveLineMap_mem_other_chart_iff i j h z.1).mp hB
    have hF : ContDiffAt ℝ ∞ (fun w : Z => (w.1⁻¹, w.2 * w.1 ^ 2)) z :=
      (contDiff_fst.contDiffAt.inv hNZ).prodMk
        (contDiff_snd.contDiffAt.mul (contDiff_fst.contDiffAt.pow 2))
    have hNear : (fun w => complexQuadraticResolutionChart j ((complexQuadraticResolutionChart i).symm w)) =ᶠ[𝓝 z]
        (fun w : Z => (w.1⁻¹, w.2 * w.1 ^ 2)) := by
      filter_upwards [(complexQuadraticResolutionMap_continuous i).continuousAt.eventually
        ((complexQuadraticResolutionChart j).open_source.eventually_mem hz)] with w hw
      exact complexQuadraticResolutionChart_change i j h w hw
    exact hF.congr_of_eventuallyEq hNear

set_option maxHeartbeats 7000000 in
/-- The half-space resolution charts have smooth changes of coordinates
throughout the actual resolution. -/
theorem complexQuadraticResolutionHalfChart_transition_contDiffOn (i j : Fin 2) :
    ContDiffOn ℝ ∞ (I ∘ (complexQuadraticResolutionHalfChart i).symm.trans
      (complexQuadraticResolutionHalfChart j) ∘ I.symm)
      (I.symm ⁻¹' ((complexQuadraticResolutionHalfChart i).symm.trans
        (complexQuadraticResolutionHalfChart j)).source ∩ range I) := by
  let c := complexQuadraticResolutionHalfChart i
  let d := complexQuadraticResolutionHalfChart j
  let c₀ := complexQuadraticResolutionChart i
  let d₀ := complexQuadraticResolutionChart j
  let S := I.symm ⁻¹' (c.symm.trans d).source ∩ range I
  intro w hw
  have hwS : w ∈ S := hw
  let z := I.symm w
  let u := complexQuadraticHalfModelLinearEquiv.symm (fourInteriorAmbientInverse w)
  have huEq : complexQuadraticHalfModelChart.symm z = u :=
    complexQuadraticHalfModelChart_inverse_ambient w hwS.2
  have hPos : 0 < w 0 := by
    have hz : z ∈ fourInteriorHalfSpaceChart.target := hwS.1.1.1.1
    change 0 < z.val 0 at hz
    rwa [show z.val = w from I.right_inv hwS.2] at hz
  have hu : c₀.symm u ∈ d₀.source := by
    have h := hwS.1.2
    change c₀.symm (complexQuadraticHalfModelChart.symm z) ∈ d.source at h
    rw [complexQuadraticResolutionHalfChart_source, huEq] at h
    exact h
  have hT := resolutionChart_transition_contDiffAt i j u hu
  have hInv := complexQuadraticHalfModelLinearEquiv.symm.contDiff.contDiffAt.comp w
    (fourInteriorAmbientInverse_contDiffAt w hPos)
  have hMed := hT.comp w hInv
  have hLin := complexQuadraticHalfModelLinearEquiv.contDiff.contDiffAt.comp w hMed
  let F (v : E) := fourInteriorAmbient (complexQuadraticHalfModelLinearEquiv
    (d₀ (c₀.symm (complexQuadraticHalfModelLinearEquiv.symm (fourInteriorAmbientInverse v)))))
  have hF : ContDiffAt ℝ ∞ F w := by
    have h := fourInteriorAmbient_contDiff.contDiffAt.comp w hLin
    exact h
  have hEq (v : E) (hv : v ∈ S) : (I ∘ c.symm.trans d ∘ I.symm) v = F v := by
    change fourInteriorAmbient (complexQuadraticHalfModelLinearEquiv
      (d₀ (c₀.symm (complexQuadraticHalfModelChart.symm (I.symm v))))) = _
    rw [complexQuadraticHalfModelChart_inverse_ambient v hv.2]
  exact hF.contDiffWithinAt.congr hEq (hEq w hwS)

private theorem resolutionOpen_nonempty : Nonempty N := by
  refine ⟨⟨complexQuadraticResolutionMap 0 (0, 0), ?_⟩⟩
  change complexQuadraticResolutionNormSquared (complexQuadraticResolutionRaw 0 (0, 0)) < (1 / 4 : ℝ) ^ 4
  rw [complexQuadraticResolutionNormSquared_raw]
  norm_num

/-- The actual open resolution disk with its ordinary smooth interior charts. -/
def complexQuadraticResolutionOpenHalfChart (d : Fin 2) : OpenPartialHomeomorph N H :=
  restrictedQuotientChart (toricRealCylinderResolutionOpen (1 / 4)) resolutionOpen_nonempty
    (complexQuadraticResolutionHalfChart d) ⊤

theorem complexQuadraticResolutionOpenHalfChart_cover (p : N) : ∃ d, p ∈ (complexQuadraticResolutionOpenHalfChart d).source := by
  obtain ⟨d, hd⟩ := complexQuadraticResolutionChart_cover p.val
  refine ⟨d, ?_⟩
  rw [complexQuadraticResolutionOpenHalfChart, restrictedQuotientChart_source,
    complexQuadraticResolutionHalfChart_source]
  exact ⟨hd, mem_univ _⟩

/-- The open resolution piece has a four-dimensional half-space atlas all
of whose charts are interior charts. -/
@[instance_reducible]
def complexQuadraticResolutionOpenChartedSpace : ChartedSpace H N where
  atlas := range complexQuadraticResolutionOpenHalfChart
  chartAt p := complexQuadraticResolutionOpenHalfChart (complexQuadraticResolutionOpenHalfChart_cover p).choose
  mem_chart_source p := (complexQuadraticResolutionOpenHalfChart_cover p).choose_spec
  chart_mem_atlas _ := mem_range_self _

/-- The retained resolution disk is a smooth interior piece of dimension four. -/
theorem complexQuadraticResolutionOpen_isManifold :
    letI := complexQuadraticResolutionOpenChartedSpace
    IsManifold I ∞ N := by
  let := complexQuadraticResolutionOpenChartedSpace
  apply isManifold_of_contDiffOn
  intro c d hc hd
  obtain ⟨i, rfl⟩ := hc
  obtain ⟨j, rfl⟩ := hd
  exact restrictedQuotientChart_transition_contDiffOn I (toricRealCylinderResolutionOpen (1 / 4)) resolutionOpen_nonempty
    (complexQuadraticResolutionHalfChart i) (complexQuadraticResolutionHalfChart j) ⊤ ⊤
    (complexQuadraticResolutionHalfChart_transition_contDiffOn i j)

theorem complexQuadraticResolutionOpenHalfChart_mem_atlas (d : Fin 2) :
    letI := complexQuadraticResolutionOpenChartedSpace
    complexQuadraticResolutionOpenHalfChart d ∈ atlas H N := by
  letI := complexQuadraticResolutionOpenChartedSpace
  exact mem_range_self d

theorem complexQuadraticResolutionOpenHalfChart_source_iff (d : Fin 2) (p : N) :
    p ∈ (complexQuadraticResolutionOpenHalfChart d).source ↔ p.val ∈ (complexQuadraticResolutionChart d).source := by
  rw [complexQuadraticResolutionOpenHalfChart, restrictedQuotientChart_source, complexQuadraticResolutionHalfChart_source]
  simp

theorem complexQuadraticResolutionOpenHalfChart_model_apply (d : Fin 2) (p : N) :
    I (complexQuadraticResolutionOpenHalfChart d p) =
      fourInteriorAmbient (complexQuadraticHalfModelLinearEquiv (complexQuadraticResolutionChart d p.val)) := rfl

theorem complexQuadraticResolutionOpenHalfChart_inverse (d : Fin 2) (w : E) (hw : w ∈ range I)
    (hz : I.symm w ∈ (complexQuadraticResolutionOpenHalfChart d).target) :
    let u := complexQuadraticHalfModelLinearEquiv.symm (fourInteriorAmbientInverse w)
    u ∈ (complexQuadraticResolutionChart d).target ∧
      ((complexQuadraticResolutionOpenHalfChart d).symm (I.symm w)).val = complexQuadraticResolutionMap d u := by
  have h := restrictedQuotientChart_inverse (toricRealCylinderResolutionOpen (1 / 4)) resolutionOpen_nonempty
    (complexQuadraticResolutionHalfChart d) ⊤ (I.symm w) hz
  refine ⟨mem_univ _, ?_⟩
  have he : ((complexQuadraticResolutionOpenHalfChart d).symm (I.symm w)).val =
      (complexQuadraticResolutionHalfChart d).symm (I.symm w) := h.2
  rw [he]
  change (complexQuadraticResolutionChart d).symm (complexQuadraticHalfModelChart.symm (I.symm w)) = _
  rw [complexQuadraticHalfModelChart_inverse_ambient w hw, complexQuadraticResolutionChart_symm]

end

end Uniruledness.AbelianCover
