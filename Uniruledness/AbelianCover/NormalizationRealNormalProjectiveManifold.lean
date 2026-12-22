import Uniruledness.AbelianCover.NormalizationRealBlowupBoundary

/-!
# The natural smooth projective normal bundle over the real fixed locus
-/

namespace Uniruledness.AbelianCover

open Bundle Function Filter Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 4 → ℝ
private abbrev B := ℝ × (U × U)
private abbrev P := ↥(realProjectivePoints (Fin 4))
private abbrev N := NormalizationRealNormalProjectiveBundle
private abbrev Z := normalizationRealNormalProjectiveCore
private abbrev X := NormalizationRealCylinderBlowup
private abbrev J := 𝓘(ℝ, U × U)

local instance normalProjectiveManifoldFiberNonempty : Nonempty P := ⟨realProjectiveCoordinateMap 0 0⟩

/-- The natural local product chart in the fixed base and projective
normal direction. -/
def normalizationRealNormalProjectiveChart (p : F) (i : Fin 4) : OpenPartialHomeomorph N (U × U) :=
  (Z.localTriv p).toOpenPartialHomeomorph.trans ((normalizationRealReflectionChart p).fixedChart.prod (realProjectiveThreeChart i))

theorem normalizationRealNormalProjectiveChart_source (p : F) (i : Fin 4) (z : N) :
    z ∈ (normalizationRealNormalProjectiveChart p i).source ↔
      z.proj ∈ (normalizationRealReflectionChart p).fixedChart.source ∧
        ((Z.localTriv p) z).2 ∈ (realProjectiveThreeChart i).source := by
  let e := (Z.localTriv p).toOpenPartialHomeomorph
  let C := (normalizationRealReflectionChart p).fixedChart
  constructor
  · intro h
    exact ⟨h.1, h.2.2⟩
  · intro h
    have hProj : (e z).1 = z.proj := (Z.localTriv p).proj_toFun z h.1
    refine ⟨h.1, ?_⟩
    change (e z).1 ∈ C.source ∧ (e z).2 ∈ (realProjectiveThreeChart i).source
    rw [hProj]
    exact h

theorem normalizationRealNormalProjectiveChart_apply (p : F) (i : Fin 4) (z : N)
    (hz : z ∈ (normalizationRealNormalProjectiveChart p i).source) :
    normalizationRealNormalProjectiveChart p i z =
      ((normalizationRealReflectionChart p).fixedChart z.proj, realProjectiveThreeChart i ((Z.localTriv p) z).2) := by
  let e := (Z.localTriv p).toOpenPartialHomeomorph
  change ((normalizationRealReflectionChart p).fixedChart (e z).1, realProjectiveThreeChart i ((e z).2)) = _
  rw [(Z.localTriv p).proj_toFun z hz.1]
  rfl

theorem normalizationRealNormalProjectiveChart_target (p : F) (i : Fin 4) (w : U × U) :
    w ∈ (normalizationRealNormalProjectiveChart p i).target ↔
      w.1 ∈ (normalizationRealReflectionChart p).fixedChart.target := by
  let C := (normalizationRealReflectionChart p).fixedChart
  let e := (Z.localTriv p).toOpenPartialHomeomorph
  change (w.1 ∈ C.target ∧ w.2 ∈ (realProjectiveThreeChart i).target) ∧
    (C.symm w.1, (realProjectiveThreeChart i).symm w.2) ∈ e.target ↔ _
  constructor
  · exact fun h => h.1.1
  · intro h
    exact ⟨⟨h, by simp⟩, ⟨C.map_target h, mem_univ _⟩⟩

theorem normalizationRealNormalProjectiveChart_inverse (p : F) (i : Fin 4) (w : U × U) :
    (normalizationRealNormalProjectiveChart p i).symm w =
      normalizationRealBlowupExceptional p i (0, w.1, w.2) := rfl

/-- Zero-radius points of the actual blow-up are precisely the natural
projective normal bundle chart parametrizations. -/
theorem normalizationRealNormalProjectiveChart_zero_domain (p : F) (i : Fin 4) (w : U × U)
    (hw : w ∈ (normalizationRealNormalProjectiveChart p i).target) :
    (0, w.1, w.2) ∈ normalizationRealBlowupParamDomain p i := by
  refine ⟨le_rfl, ?_⟩
  apply (normalizationComplexCylinderReflectionChart_target p _).mpr
  have h := (normalizationRealNormalProjectiveChart_target p i w).mp hw
  have hA : realNormalBlowupAmbientPoint i ((0, w.1, w.2) : B) = (w.1, (0 : V)) := by simp [realNormalBlowupAmbientPoint]
  rw [hA]
  constructor
  · change (w.1, (0 : U)) ∈ (normalizationRealReflectionChart p).ambientChart.target at h
    simpa [normalizationRealCylinderAmbient] using h
  · simp [normalizationRealCylinderTime]

/-- The actual fixed-base product charts cover the entire projective
normal bundle. -/
theorem normalizationRealNormalProjectiveChart_cover (z : N) :
    ∃ (p : F) (i : Fin 4), z ∈ (normalizationRealNormalProjectiveChart p i).source := by
  obtain ⟨p, i, h⟩ := normalizationRealBlowupExceptional_cover z
  exact ⟨p, i, (normalizationRealNormalProjectiveChart_source p i z).mpr
    ((normalizationRealBlowupExceptional_mem_chart_iff p i z).mp h)⟩

/-- The natural bundle transition is the zero-radius specialization of
the already smooth divided-normal transition. -/
theorem normalizationRealNormalProjectiveChart_transition (p q : F) (i j : Fin 4) (w : U × U)
    (hw : w ∈ ((normalizationRealNormalProjectiveChart p i).symm.trans (normalizationRealNormalProjectiveChart q j)).source) :
    ((normalizationRealNormalProjectiveChart p i).symm.trans (normalizationRealNormalProjectiveChart q j)) w =
      (realNormalBlowupTransition (normalizationRealCylinderTransition p q) i j (0, w.1, w.2)).2 ∧
    (0, w.1, w.2) ∈ normalizationRealBlowupTransitionDomain p q i j := by
  let z := (normalizationRealNormalProjectiveChart p i).symm w
  let u : normalizationRealBlowupParamDomain p i :=
    ⟨(0, w.1, w.2), normalizationRealNormalProjectiveChart_zero_domain p i w hw.1⟩
  have hParam : normalizationRealBlowupParam p i u = (Sum.inr z : X) := by
    rw [normalizationRealBlowupParam_zero p i u rfl]
    rfl
  have hData := (normalizationRealNormalProjectiveChart_source q j z).mp hw.2
  have hSrc : (Sum.inr z : X) ∈ normalizationRealBlowupChartSource q j :=
    (normalizationRealBlowupExceptional_mem_chart_iff q j z).mpr hData
  have hOv := (normalizationRealBlowupParam_mem_overlap_iff p q i j u).mp (hParam.symm ▸ hSrc)
  have hEq := normalizationRealBlowupParam_chartChange p q i j u hOv
  rw [hParam, normalizationRealBlowupPartialChart_exceptional_apply q j z hSrc] at hEq
  refine ⟨?_, hOv⟩
  change normalizationRealNormalProjectiveChart q j z = _
  rw [normalizationRealNormalProjectiveChart_apply q j z hw.2]
  exact congrArg Prod.snd hEq

/-- The genuine bundle transition is smooth in the real six-dimensional
product coordinates. -/
theorem normalizationRealNormalProjectiveChart_transition_contDiffOn (p q : F) (i j : Fin 4) :
    ContDiffOn ℝ ∞ ((normalizationRealNormalProjectiveChart p i).symm.trans (normalizationRealNormalProjectiveChart q j))
      ((normalizationRealNormalProjectiveChart p i).symm.trans (normalizationRealNormalProjectiveChart q j)).source := by
  intro w hw
  have h := normalizationRealNormalProjectiveChart_transition p q i j w hw
  have hF := (normalizationRealBlowupTransition_contDiffOn p q i j).contDiffAt
    ((normalizationRealBlowupTransitionDomain_isOpen p q i j).mem_nhds h.2)
  have hAt : ContDiffAt ℝ ∞ (fun v : U × U =>
      (realNormalBlowupTransition (normalizationRealCylinderTransition p q) i j (0, v.1, v.2)).2) w :=
    contDiff_snd.contDiffAt.comp w (hF.comp w (contDiff_const.prodMk contDiff_id).contDiffAt)
  exact hAt.contDiffWithinAt.congr (fun v hv => (normalizationRealNormalProjectiveChart_transition p q i j v hv).1) h.1

/-- Ordinary product charts of the actual smooth exceptional bundle. -/
@[instance_reducible]
def normalizationRealNormalProjectiveChartedSpace : ChartedSpace (U × U) N where
  atlas := range (fun a : F × Fin 4 => normalizationRealNormalProjectiveChart a.1 a.2)
  chartAt z := normalizationRealNormalProjectiveChart
    (normalizationRealNormalProjectiveChart_cover z).choose
    (normalizationRealNormalProjectiveChart_cover z).choose_spec.choose
  mem_chart_source z := (normalizationRealNormalProjectiveChart_cover z).choose_spec.choose_spec
  chart_mem_atlas z := mem_range_self ((normalizationRealNormalProjectiveChart_cover z).choose,
    (normalizationRealNormalProjectiveChart_cover z).choose_spec.choose)

theorem normalizationRealNormalProjective_isManifold :
    letI := normalizationRealNormalProjectiveChartedSpace
    IsManifold J ∞ N := by
  letI := normalizationRealNormalProjectiveChartedSpace
  apply isManifold_of_contDiffOn
  intro c e hc he
  obtain ⟨⟨p, i⟩, rfl⟩ := hc
  obtain ⟨⟨q, j⟩, rfl⟩ := he
  have h := normalizationRealNormalProjectiveChart_transition_contDiffOn p q i j
  simpa using h

end

end Uniruledness.AbelianCover
