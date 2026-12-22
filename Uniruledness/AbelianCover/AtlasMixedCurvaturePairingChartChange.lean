import Uniruledness.AbelianCover.AtlasDeRhamMixedCurvaturePairing
import Uniruledness.AbelianCover.AtlasSurfaceCurvaturePairing
import Uniruledness.AbelianCover.FiniteAtlasTopFormIntegral
import Uniruledness.AbelianCover.HolomorphicAtlasChange
import Uniruledness.AbelianCover.HolomorphicAtlasDeRhamRestriction

/-!
# The integrated triple curvature pairing is independent of the compatible atlas
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory MeasureTheory.Measure Set ContinuousAlternatingMap
open scoped BigOperators ContDiff

noncomputable section

section Restriction

variable {M E I J : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  {d : J → OpenPartialHomeomorph M E}

/-- Changing to a covering subfamily of the same coordinate charts is restriction. -/
theorem atlasDeRhamTwo_change_eq_restrict (r : I → J) {s : M → J}
    (hDD : ∀ i j x, x ∈ ((d i).symm.trans (d j)).source → AnalyticAt ℂ ((d i).symm.trans (d j)) x)
    (hs : ∀ x, x ∈ (d (s x)).source) (a : AtlasDeRhamTwo d (holomorphicAtlasDerivative d)) :
    atlasDeRhamTwo_change (c := d ∘ r) (fun i j => hDD (r i) (r j)) hDD (fun i => hDD (r i)) hs a =
      atlasDeRhamTwo_restrictLinear d (holomorphicAtlasDerivative d) r a := by
  refine Quotient.inductionOn a fun η => ?_
  change (Submodule.Quotient.mk
    (closedChartTwoForms_change (c := d ∘ r) (fun i j => hDD (r i) (r j)) hDD (fun i => hDD (r i)) hs η) :
      AtlasDeRhamTwo (d ∘ r) _) = Submodule.Quotient.mk (closedChartTwoForms_restrict d _ r η)
  rw [atlasDeRhamTwo_classes_eq_iff]
  refine ⟨0, fun i x hx => ?_⟩
  let j := s ((d (r i)).symm x)
  let T := (d (r i)).symm.trans (d j)
  have hT : x ∈ T.source := ⟨hx, hs _⟩
  have hDiff := (hDD (r i) j x hT).differentiableAt.fderiv_restrictScalars ℝ
  have hComp := smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible η) (r i) j x hT
  change (η.val j (T x)).compContinuousLinearMap (fderiv ℝ (T : E → E) x) - η.val (r i) x =
    extDeriv (0 : E → E [⋀^Fin 1]→L[ℝ] ℝ) x
  rw [hDiff, ← hComp, sub_self, chartForm_extDeriv_zero]

end Restriction

variable {M E I J : Type*} [TopologicalSpace M] [CompactSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [HasContDiffBump E]
  [Fintype I] [Fintype J] {μ : Measure E} [IsAddHaarMeasure μ]
  {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph M E}

omit [CompactSpace M] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] [HasContDiffBump E] [Fintype I] [Fintype J] in
private theorem continuousOn_chartChange_of_local
    {s : M → J} (hs : ∀ q, q ∈ (d (s q)).source)
    (hCD : ∀ i j x, x ∈ ((c i).symm.trans (d j)).source → ContinuousAt ((c i).symm.trans (d j)) x)
    (w : M → ℝ) (hw : ∀ j, ContinuousOn (fun x => w ((d j).symm x)) (d j).target) (i : I) :
    ContinuousOn (fun x => w ((c i).symm x)) (c i).target := by
  apply (c i).open_target.continuousOn_iff.mpr
  intro x hx
  let j := s ((c i).symm x)
  let T := (c i).symm.trans (d j)
  have hxT : x ∈ T.source := ⟨hx, hs _⟩
  have hy : T x ∈ (d j).target := (T.map_source hxT).1
  have hW := (hw j).continuousAt ((d j).open_target.mem_nhds hy)
  apply (hW.comp (hCD i j x hxT)).congr
  filter_upwards [T.open_source.eventually_mem hxT] with y hy
  exact congrArg w ((d j).left_inv hy.2)

private abbrev AC := holomorphicAtlasDerivative c
private abbrev AD := holomorphicAtlasDerivative d

private def tripleWedgeForm {c : I → OpenPartialHomeomorph M E} {A : I → I → E → E →L[ℂ] E}
    (D H K : closedChartTwoForms c A) (i : I) (x : E) : E [⋀^Fin 6]→L[ℝ] ℝ :=
  coordinateWedgeTwo (D.val i x) ((closedChartTwoForms_mixedWedge H K).val i x)

omit [CompactSpace M] [CompleteSpace E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I] [Fintype J] in
private theorem tripleWedgeForm_continuousOn {c : I → OpenPartialHomeomorph M E} {A : I → I → E → E →L[ℂ] E}
    (D H K : closedChartTwoForms c A) (i : I) : ContinuousOn (tripleWedgeForm D H K i) (c i).target := by
  let β := closedChartTwoForms_mixedWedge H K
  exact (coordinateWedgeTwo_smooth_closed_of_closed (c i).open_target (D.val i) (β.val i)
    (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible D) i) (closedChartTwoForms_closed D i)
    (smoothCompatibleChartForms_smooth β.property i) (closedChartTwoForms_mixedWedge_closed H K i)).1.continuousOn

variable (b : Module.Basis (Fin 6) ℝ E) (p : I → M → ℝ) (q : J → M → ℝ)
  (hpOne : ∀ x, ∑ i, p i x = 1) (hqOne : ∀ x, ∑ j, q j x = 1)
  (hpSupp : ∀ i, tsupport (p i) ⊆ (c i).source) (hqSupp : ∀ j, tsupport (q j) ⊆ (d j).source)
  (hpSmooth : ∀ i j, ContDiffOn ℝ 1 (fun x => p j ((c i).symm x)) (c i).target)
  (hqSmooth : ∀ i j, ContDiffOn ℝ 1 (fun x => q j ((d i).symm x)) (d i).target)
  {s : M → J} {t : M → I} (hs : ∀ u, u ∈ (d (s u)).source) (ht : ∀ u, u ∈ (c (t u)).source)
  (hCC : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ ((c i).symm.trans (c j)) x)
  (hDD : ∀ i j x, x ∈ ((d i).symm.trans (d j)).source → AnalyticAt ℂ ((d i).symm.trans (d j)) x)
  (hCD : ∀ i j x, x ∈ ((c i).symm.trans (d j)).source → AnalyticAt ℂ ((c i).symm.trans (d j)) x)
  (hDC : ∀ i j x, x ∈ ((d i).symm.trans (c j)).source → AnalyticAt ℂ ((d i).symm.trans (c j)) x)

include ht hDC in
set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Rewriting all three classes in a second atlas preserves their mixed curvature integral. -/
theorem atlasDeRhamTwoMixedCurvaturePairing_changeAtlas (D H K : AtlasDeRhamTwo d (AD (d := d))) :
    let R := atlasDeRhamTwo_change hCC hDD hCD hs
    atlasDeRhamTwoMixedCurvaturePairing (μ := μ) b c (AC (c := c)) p hpOne hpSupp hpSmooth
      (fun i j x hx => (hCC i j x hx).contDiffAt) (fun i j x hx => (hCC i j x hx).differentiableAt.hasFDerivAt)
      (R D) (R H) (R K) =
    atlasDeRhamTwoMixedCurvaturePairing (μ := μ) b d (AD (d := d)) q hqOne hqSupp hqSmooth
      (fun i j x hx => (hDD i j x hx).contDiffAt) (fun i j x hx => (hDD i j x hx).differentiableAt.hasFDerivAt)
      D H K := by
  refine Quotient.inductionOn D fun D₀ => Quotient.inductionOn H fun H₀ => Quotient.inductionOn K fun K₀ => ?_
  let P := closedChartTwoForms_change hCC hDD hCD hs
  let η := tripleWedgeForm (P D₀) (P H₀) (P K₀)
  let θ := tripleWedgeForm D₀ H₀ K₀
  let L (i : I) (j : J) (x : E) := fderiv ℂ ((c i).symm.trans (d j)) x
  have hForm (i j x) (hx : x ∈ ((c i).symm.trans (d j)).source) :
      η i x = (θ j (((c i).symm.trans (d j)) x)).compContinuousLinearMap ((L i j x).restrictScalars ℝ) := by
    let T := (c i).symm.trans (d j)
    have hF (β : closedChartTwoForms d (AD (d := d))) : (P β).val i x =
        (β.val j (T x)).compContinuousLinearMap ((L i j x).restrictScalars ℝ) := by
      have hDiff := (hCD i j x hx).differentiableAt.fderiv_restrictScalars ℝ
      have hForm := (atlasChartForm_change_eventuallyEq hDD hCD hs (closedChartTwoForms_compatible β) i j x hx).eq_of_nhds
      change (P β).val i x = (β.val j (T x)).compContinuousLinearMap (fderiv ℝ (T : E → E) x) at hForm
      rwa [hDiff] at hForm
    change coordinateWedgeTwo ((P D₀).val i x)
      (coordinateWedgeTwo ((P H₀).val i x) (coordinateTwoFormPower ((P K₀).val i x) 1)) = _
    rw [hF D₀, hF H₀, hF K₀, coordinateTwoFormPower_pullback, coordinateWedgeTwo_pullback, coordinateWedgeTwo_pullback]
    rfl
  have hpc (i : I) (j : J) : ContinuousOn (fun x => p i ((d j).symm x)) (d j).target :=
    continuousOn_chartChange_of_local ht (fun j i x hx => (hDC j i x hx).continuousAt) (p i)
      (fun l => (hpSmooth l i).continuousOn) j
  have hqc (i : I) (j : J) : ContinuousOn (fun x => q j ((c i).symm x)) (c i).target :=
    continuousOn_chartChange_of_local hs (fun i j x hx => (hCD i j x hx).continuousAt) (q j)
      (fun l => (hqSmooth l j).continuousOn) i
  have hc (i : I) (j : J) : IntegrableOn (fun x => (p i ((c i).symm x) * q j ((c i).symm x)) * η i x b)
      (c i).target μ := by
    have hCont : ContinuousOn (fun x => q j ((c i).symm x) * η i x b) (c i).target :=
      (hqc i j).mul ((continuous_eval_const (b : Fin 6 → E)).comp_continuousOn
        (tripleWedgeForm_continuousOn (P D₀) (P H₀) (P K₀) i))
    simpa only [mul_assoc] using
      integrableOn_weightedChartDensity (μ := μ) (c i) (p i) _ (hpSupp i)
        (hpSmooth i i).continuousOn hCont
  have hd (i : I) (j : J) : IntegrableOn (fun x => (p i ((d j).symm x) * q j ((d j).symm x)) * θ j x b)
      (d j).target μ := by
    have hCont : ContinuousOn (fun x => p i ((d j).symm x) * θ j x b) (d j).target :=
      (hpc i j).mul ((continuous_eval_const (b : Fin 6 → E)).comp_continuousOn
        (tripleWedgeForm_continuousOn D₀ H₀ K₀ j))
    have hInt := integrableOn_weightedChartDensity (μ := μ) (d j) (q j) _ (hqSupp j)
      (hqSmooth j j).continuousOn hCont
    exact (show (fun x => p i ((d j).symm x) * q j ((d j).symm x) * θ j x b) =
        (fun x => q j ((d j).symm x) * (p i ((d j).symm x) * θ j x b)) by
      funext x
      rw [← mul_assoc, mul_comm (q j ((d j).symm x))]).symm ▸ hInt
  let hDerivC (i j x) (hx : x ∈ ((c i).symm.trans (c j)).source) := (hCC i j x hx).differentiableAt.hasFDerivAt
  let hDerivD (i j x) (hx : x ∈ ((d i).symm.trans (d j)).source) := (hDD i j x hx).differentiableAt.hasFDerivAt
  change atlasDeRhamTwoMixedCurvaturePairing (μ := μ) b c _ p hpOne hpSupp hpSmooth
      (fun i j x hx => (hCC i j x hx).contDiffAt) hDerivC
      (Submodule.Quotient.mk (P D₀)) (Submodule.Quotient.mk (P H₀)) (Submodule.Quotient.mk (P K₀)) =
    atlasDeRhamTwoMixedCurvaturePairing (μ := μ) b d _ q hqOne hqSupp hqSmooth
      (fun i j x hx => (hDD i j x hx).contDiffAt) hDerivD
      (Submodule.Quotient.mk D₀) (Submodule.Quotient.mk H₀) (Submodule.Quotient.mk K₀)
  rw [atlasDeRhamTwoMixedCurvaturePairing_mk, atlasDeRhamTwoMixedCurvaturePairing_mk]
  exact finiteAtlasTopFormIntegral_eq (μ := μ) b c d L p q η θ hpOne hqOne
    (fun i => (subset_tsupport _).trans (hpSupp i)) (fun j => (subset_tsupport _).trans (hqSupp j))
    (fun i j x hx => (hCD i j x hx).differentiableAt.hasFDerivAt) hForm hc hd

end

end Uniruledness.AbelianCover
