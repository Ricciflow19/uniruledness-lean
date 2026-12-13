import Uniruledness.AbelianCover.FermatPowerTranslationAtlas

/-!
# The product manifold of Fermat powers has identity tangent transitions
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev E := fermatProjectiveComplexCurve
private abbrev V (m : ℕ) := Fin m → ℂ
private abbrev T (m : ℕ) := Fin m → E

local instance : ChartedSpace ℂ E := fermatTranslationChartedSpace

/-- The ordinary product charted space associated to the Fermat atlas. -/
abbrev fermatPowerChartedSpace (m : ℕ) : ChartedSpace (V m) (T m) :=
  piChartedSpace (fun _ : Fin m => ℂ) (fun _ : Fin m => E)

local instance (m : ℕ) : ChartedSpace (V m) (T m) := fermatPowerChartedSpace m

private theorem fermatPower_atlas_chart {m : ℕ} (e : OpenPartialHomeomorph (T m) (V m))
    (he : e ∈ atlas (V m) (T m)) :
    ∃ C : Fin m → FermatProjectiveTranslationChart, fermatPowerChart C = e := by
  change e ∈ OpenPartialHomeomorph.pi '' (univ : Set (Fin m)).pi
    (fun _ => atlas ℂ E) at he
  obtain ⟨f, hf, rfl⟩ := he
  have h i : ∃ C : FermatProjectiveTranslationChart, C.chart = f i := hf i (mem_univ i)
  let C (i : Fin m) := (h i).choose
  have hC (i : Fin m) : (C i).chart = f i := (h i).choose_spec
  exact ⟨C, congrArg OpenPartialHomeomorph.pi (funext hC)⟩

private theorem fermatPower_transition_eventuallyEq {m : ℕ}
    (C D : Fin m → FermatProjectiveTranslationChart) (z : V m)
    (hz : z ∈ ((fermatPowerChart C).symm.trans (fermatPowerChart D)).source) :
    ∃ b : V m, (fun v => fermatPowerChart D ((fermatPowerChart C).symm v)) =ᶠ[𝓝 z]
      fun v => v + b := by
  let A := fermatPowerChart C
  let B := fermatPowerChart D
  change z ∈ (A.symm.trans B).source at hz
  rw [OpenPartialHomeomorph.trans_source] at hz
  have hSource := A.map_target hz.1
  obtain ⟨b, hb⟩ := fermatPower_overlap_translation C D (A.symm z) hSource hz.2
  refine ⟨b, ?_⟩
  filter_upwards [(A.symm.continuousAt hz.1).eventually hb, A.open_target.eventually_mem hz.1]
    with v hv hvT
  change B (A.symm v) = A (A.symm v) + b at hv
  exact hv.trans (congrArg (fun u => u + b) (A.right_inv hvT))

/-- The ordinary atlas transitions of a finite Fermat power are holomorphic. -/
theorem fermatPowerChartAt_transition_analyticAt (m : ℕ) (p q : T m) (z : V m)
    (hz : z ∈ ((chartAt (V m) p).symm.trans (chartAt (V m) q)).source) :
    AnalyticAt ℂ ((chartAt (V m) p).symm.trans (chartAt (V m) q)) z := by
  obtain ⟨C, hC⟩ := fermatPower_atlas_chart _ (chart_mem_atlas (V m) p)
  obtain ⟨D, hD⟩ := fermatPower_atlas_chart _ (chart_mem_atlas (V m) q)
  rw [← hC, ← hD] at hz ⊢
  obtain ⟨b, hb⟩ := fermatPower_transition_eventuallyEq C D z hz
  exact (analyticAt_id.add (analyticAt_const (v := b))).congr hb.symm

/-- The ordinary atlas transitions of a finite Fermat power have identity complex differential. -/
theorem fermatPowerChartAt_transition_fderiv (m : ℕ) (p q : T m) (z : V m)
    (hz : z ∈ ((chartAt (V m) p).symm.trans (chartAt (V m) q)).source) :
    fderiv ℂ ((chartAt (V m) p).symm.trans (chartAt (V m) q)) z = ContinuousLinearMap.id ℂ (V m) := by
  obtain ⟨C, hC⟩ := fermatPower_atlas_chart _ (chart_mem_atlas (V m) p)
  obtain ⟨D, hD⟩ := fermatPower_atlas_chart _ (chart_mem_atlas (V m) q)
  rw [← hC, ← hD] at hz ⊢
  obtain ⟨b, hb⟩ := fermatPower_transition_eventuallyEq C D z hz
  exact (hb.fderiv_eq (𝕜 := ℂ)).trans ((hasFDerivAt_id z).add_const b).fderiv

/-- With its product charts, every finite Fermat power is a real and
complex analytic manifold. -/
theorem fermatPower_isManifold (m : ℕ) (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 (V m)] : IsManifold (𝓘(𝕜, V m)) ω (T m) := by
  apply isManifold_of_contDiffOn
  intro e f he hf
  obtain ⟨C, rfl⟩ := fermatPower_atlas_chart e he
  obtain ⟨D, rfl⟩ := fermatPower_atlas_chart f hf
  intro z hz
  obtain ⟨b, hb⟩ := fermatPower_transition_eventuallyEq C D z hz.1
  have hAdd : ContDiffAt 𝕜 ω (fun v : V m => v + b) z := contDiffAt_id.add contDiffAt_const
  exact (hAdd.congr_of_eventuallyEq hb).contDiffWithinAt

local instance (m : ℕ) : IsManifold (𝓘(ℝ, V m)) ω (T m) := fermatPower_isManifold m ℝ

set_option backward.isDefEq.respectTransparency false in
/-- The real tangent bundle transitions of every finite Fermat power
are the identity on each overlap. -/
theorem fermatPowerTangentCoordChange_eq_id {m : ℕ} (x y p : T m)
    (hx : p ∈ (chartAt (V m) x).source) (hy : p ∈ (chartAt (V m) y).source) :
    tangentCoordChange (𝓘(ℝ, V m)) x y p = ContinuousLinearMap.id ℝ (V m) := by
  obtain ⟨C, hC⟩ := fermatPower_atlas_chart _ (chart_mem_atlas (V m) x)
  obtain ⟨D, hD⟩ := fermatPower_atlas_chart _ (chart_mem_atlas (V m) y)
  have hF := fermatPower_overlap_hasFDerivAt C D p (hC.symm ▸ hx) (hD.symm ▸ hy)
  have hz : extChartAt (𝓘(ℝ, V m)) x p = fermatPowerChart C p := by
    change chartAt (V m) x p = _
    rw [← hC]
  have hRange : range (𝓘(ℝ, V m) : V m → V m) = univ := range_id
  rw [tangentCoordChange_def, hRange, fderivWithin_univ, hz, extChartAt_coe, extChartAt_coe_symm, ← hC, ← hD]
  exact hF.fderiv

local instance (m : ℕ) : IsManifold (𝓘(ℂ, V m)) ω (T m) := fermatPower_isManifold m ℂ

set_option backward.isDefEq.respectTransparency false in
/-- The complex tangent coordinate change is the identity as well. -/
theorem fermatPowerComplexTangentCoordChange_eq_id {m : ℕ} (x y p : T m)
    (hx : p ∈ (chartAt (V m) x).source) (hy : p ∈ (chartAt (V m) y).source) :
    tangentCoordChange (𝓘(ℂ, V m)) x y p = ContinuousLinearMap.id ℂ (V m) := by
  obtain ⟨C, hC⟩ := fermatPower_atlas_chart _ (chart_mem_atlas (V m) x)
  obtain ⟨D, hD⟩ := fermatPower_atlas_chart _ (chart_mem_atlas (V m) y)
  let A := fermatPowerChart C
  let B := fermatPowerChart D
  have hpA : p ∈ A.source := by
    change p ∈ (fermatPowerChart C).source
    rwa [hC]
  have hpB : p ∈ B.source := by
    change p ∈ (fermatPowerChart D).source
    rwa [hD]
  have hpAB : A p ∈ (A.symm.trans B).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨A.map_source hpA, ?_⟩
    change A.symm (A p) ∈ B.source
    rwa [A.left_inv hpA]
  obtain ⟨b, hb⟩ := fermatPower_transition_eventuallyEq C D (A p) hpAB
  have hF : HasFDerivAt (fun z => B (A.symm z)) (ContinuousLinearMap.id ℂ (V m)) (A p) :=
    ((hasFDerivAt_id (A p)).add_const b).congr_of_eventuallyEq hb
  have hz : extChartAt (𝓘(ℂ, V m)) x p = A p := by
    change chartAt (V m) x p = _
    rw [← hC]
  have hRange : range (𝓘(ℂ, V m) : V m → V m) = univ := range_id
  rw [tangentCoordChange_def, hRange, fderivWithin_univ, hz, extChartAt_coe, extChartAt_coe_symm, ← hC, ← hD]
  exact hF.fderiv

end

end Uniruledness.AbelianCover
