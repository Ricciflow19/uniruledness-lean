import Uniruledness.AbelianCover.AffinePerturbationImmersion
import Uniruledness.AbelianCover.RegularZeroSetDimension
import Uniruledness.AbelianCover.SmoothRetractionSubmersion

/-! The directional-degeneracy parameters are thin on any
chosen part of a coordinate space where the feature is active. -/

namespace Uniruledness.AbelianCover

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {D W E F M : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

local notation "Par" => W →L[ℝ] E

/-- Parameters producing a nonzero tangent kernel on the
active set. -/
def linearFeatureRelativeDegeneracyParameters
    (U : Set E) (h : D → E) (s : D → W) (r : E → M) (T : Set D) : Set Par :=
  let Q := linearFeaturePerturbedValue h s
  Prod.fst '' {z : Par × (D × D) | z.2.1 ∈ T ∧ z.2.2 ≠ 0 ∧ Q z.1 z.2.1 ∈ U ∧
    mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) (r ∘ Q z.1) z.2.1 z.2.2 = 0}

set_option maxHeartbeats 6500000 in
/-- Failure of immersion has codimension cost equal to the
target dimension, where feature variations independently
control a first derivative while fixing the value. -/
theorem dimH_linearFeatureRelativeDegeneracyParameters_le
    {U : Set E} (hU : IsOpen U) {h : D → E} {s : D → W} {r : E → M} {T : Set D}
    (hh : ContDiff ℝ ∞ h) (hs : ContDiff ℝ ∞ s)
    (hSep : ∀ x ∈ T, ∀ v : D, v ≠ 0 → ∀ w : E,
      ∃ A : Par, A (s x) = 0 ∧ A (fderiv ℝ s x v) = w)
    (hr : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ r U)
    (hSub : ∀ y ∈ U, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) r y)) :
    dimH (linearFeatureRelativeDegeneracyParameters (F := F) U h s r T) ≤
      (finrank ℝ (Par × (D × D)) - finrank ℝ F : ℕ) := by
  let Q := linearFeaturePerturbedValue h s
  let B : Set (Par × (D × D)) := {z | z.2.1 ∈ T ∧ z.2.2 ≠ 0 ∧ Q z.1 z.2.1 ∈ U ∧
    mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) (r ∘ Q z.1) z.2.1 z.2.2 = 0}
  change dimH (Prod.fst '' B) ≤ _
  refine dimH_badParameters_le_of_locally_regular_zeros (P := Par) (A := D × D)
    (S := B) (X := D × D) (F := F) ?_
  intro z hz
  let A := z.1
  let t := z.2.1
  let v := z.2.2
  have hQ : Q A t ∈ U := hz.2.2.1
  let m := r (Q A t)
  let d := extChartAt 𝓘(ℝ, F) m
  let g := d ∘ r
  have hQA (A' : Par) : ContDiff ℝ ∞ (Q A') := hh.add (A'.contDiff.comp hs)
  have hR {q : E} (hq : q ∈ U) := (hr q hq).contMDiffAt (hU.mem_nhds hq)
  have hRS : r (Q A t) ∈ d.source := mem_extChartAt_source m
  have hg : ContDiffAt ℝ ∞ g (Q A t) :=
    ((contMDiffAt_extChartAt (x := m)).comp (Q A t) (hR hQ)).contDiffAt
  have hSub' : Surjective (fderiv ℝ g (Q A t)) :=
    fderiv_extChartAt_comp_surjective (hR hQ) hRS (hSub _ hQ)
  obtain ⟨L, hL, hRank⟩ := linearFeaturePerturbation_direction_regular hh.contDiffAt hs.contDiffAt
    hg (hSep t hz.1 v hz.2.1) hSub'
  have hZero (w : Par × (D × D)) (hwU : Q w.1 w.2.1 ∈ U)
      (hwS : r (Q w.1 w.2.1) ∈ d.source)
      (hw : mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) (r ∘ Q w.1) w.2.1 w.2.2 = 0) :
      linearFeaturePerturbedDirection h s g w = 0 := by
    have hAt : ContMDiffAt 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ (r ∘ Q w.1) w.2.1 :=
      (hR hwU).comp w.2.1 (hQA w.1).contDiffAt.contMDiffAt
    have hd : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ d (r (Q w.1 w.2.1)) :=
      contMDiffAt_extChartAt' (by simpa [d] using hwS)
    have hgAt : ContDiffAt ℝ ∞ g (Q w.1 w.2.1) := (hd.comp _ (hR hwU)).contDiffAt
    rw [← fderiv_linearFeaturePerturbedValue_direction (hh.differentiable (by simp) _)
      (hs.differentiable (by simp) _) (g := g) (A := w.1) (v := w.2.2)
      (hgAt.differentiableAt (by simp))]
    change fderiv ℝ (d ∘ (r ∘ Q w.1)) w.2.1 w.2.2 = 0
    rw [fderiv_extChartAt_comp_eq hAt hwS]
    change mvfderiv 𝓘(ℝ, F) d (r (Q w.1 w.2.1))
      (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) (r ∘ Q w.1) w.2.1 w.2.2) = 0
    rw [hw, map_zero]
  refine ⟨id, linearFeaturePerturbedDirection h s g, L, continuousAt_id, hL, hRank,
    hZero z hQ hRS hz.2.2.2, ?_⟩
  let J (w : Par × (D × D)) : Par × D := (w.1, w.2.1)
  have hJ : ContinuousAt J z := continuousAt_fst.prodMk (continuous_fst.continuousAt.comp continuousAt_snd)
  have hQcont : ContinuousAt (fun w : Par × D => Q w.1 w.2) (J z) :=
    (contDiffAt_linearFeaturePerturbedValue (a := J z) hh.contDiffAt hs.contDiffAt).continuousAt
  have hVcont : ContinuousAt (fun w : Par × (D × D) => Q w.1 w.2.1) z := hQcont.comp hJ
  have hRcont : ContinuousAt (fun w : Par × (D × D) => r (Q w.1 w.2.1)) z :=
    ContinuousAt.comp (f := fun w : Par × (D × D) => Q w.1 w.2.1) (g := r)
      (hR hQ).continuousAt hVcont
  have hDS : ∀ᶠ y in 𝓝 m, y ∈ d.source := by
    simpa only [d, extChartAt_source] using ((chartAt F m).open_source.eventually_mem (mem_chart_source F m))
  have hEv : ∀ᶠ w : Par × (D × D) in 𝓝 z, r (Q w.1 w.2.1) ∈ d.source :=
    hRcont.eventually hDS
  filter_upwards [hEv] with w hwS hw
  exact hZero w hw.2.2.1 hwS hw.2.2.2

end

end Uniruledness.AbelianCover
