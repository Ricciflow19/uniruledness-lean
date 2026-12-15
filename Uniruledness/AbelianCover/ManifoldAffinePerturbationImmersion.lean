import Uniruledness.AbelianCover.AffinePerturbationImmersion
import Uniruledness.AbelianCover.ManifoldAffinePerturbationCollision

/-! Failure of immersion in any one source chart imposes a regular
equation in the parameter, the point, and the nonzero direction. -/

namespace Uniruledness.AbelianCover

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {V E D F X M : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℝ, D) ∞ X]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

local notation "Par" => (V × ℝ) →L[ℝ] E

/-- Parameter values for which the perturbed map has a nonzero tangent
kernel in a particular source chart, at a point in the smooth domain
of the target retraction. -/
def affineChartDegeneracyParameters
    (U : Set E) (h : X → E) (s : X → V) (r : E → M) (p : X) : Set Par :=
  let c := extChartAt 𝓘(ℝ, D) p
  let Q (A : Par) (t : D) := affinePerturbedValue (h ∘ c.symm) (s ∘ c.symm) A t
  Prod.fst '' {z : Par × (D × D) | z.2.1 ∈ c.target ∧ z.2.2 ≠ 0 ∧ Q z.1 z.2.1 ∈ U ∧
    mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) (r ∘ Q z.1) z.2.1 z.2.2 = 0}

set_option maxHeartbeats 6200000 in
/-- The parameters where immersion fails in one chart satisfy the same
Hausdorff dimension bound as collision parameters. -/
theorem dimH_affineChartDegeneracyParameters_le
    {U : Set E} (hU : IsOpen U) {h : X → E} {s : X → V} {r : E → M}
    (hh : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ h)
    (hs : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, V) ∞ s)
    (hImm : ∀ x, Injective (mvfderiv 𝓘(ℝ, D) s x))
    (hr : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ r U)
    (hSub : ∀ y ∈ U, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) r y))
    (p : X) :
    dimH (affineChartDegeneracyParameters (D := D) (F := F) U h s r p) ≤ (finrank ℝ (Par × (D × D)) - finrank ℝ F : ℕ) := by
  let c := extChartAt 𝓘(ℝ, D) p
  let H := h ∘ c.symm
  let S := s ∘ c.symm
  let Q := affinePerturbedValue H S
  let B : Set (Par × (D × D)) := {z | z.2.1 ∈ c.target ∧ z.2.2 ≠ 0 ∧ Q z.1 z.2.1 ∈ U ∧
    mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) (r ∘ Q z.1) z.2.1 z.2.2 = 0}
  change dimH (Prod.fst '' B) ≤ _
  refine dimH_badParameters_le_of_locally_regular_zeros (P := Par) (A := D × D)
    (S := B) (X := D × D) (F := F) ?_
  intro z hz
  let A := z.1
  let t := z.2.1
  let v := z.2.2
  have hT : t ∈ c.target := hz.1
  have hV : v ≠ 0 := hz.2.1
  have hQ : Q A t ∈ U := hz.2.2.1
  let m := r (Q A t)
  let d := extChartAt 𝓘(ℝ, F) m
  let g := d ∘ r
  have hc (y : D) (hy : y ∈ c.target) : ContMDiffAt 𝓘(ℝ, D) 𝓘(ℝ, D) ∞ c.symm y :=
    (contMDiffOn_extChartAt_symm p y hy).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hy)
  have hH (y : D) (hy : y ∈ c.target) : ContDiffAt ℝ ∞ H y := ((hh _).comp y (hc y hy)).contDiffAt
  have hS (y : D) (hy : y ∈ c.target) : ContDiffAt ℝ ∞ S y := ((hs _).comp y (hc y hy)).contDiffAt
  have hQA (B : Par) (y : D) (hy : y ∈ c.target) : ContDiffAt ℝ ∞ (Q B) y :=
    (hH y hy).add (B.contDiff.contDiffAt.comp y ((hS y hy).prodMk contDiffAt_const))
  have hR {q : E} (hq : q ∈ U) := (hr q hq).contMDiffAt (hU.mem_nhds hq)
  have hRS : r (Q A t) ∈ d.source := mem_extChartAt_source m
  have hg : ContDiffAt ℝ ∞ g (Q A t) := (contMDiffAt_extChartAt (x := m)).comp (Q A t) (hR hQ) |>.contDiffAt
  have hSub' : Surjective (fderiv ℝ g (Q A t)) := fderiv_extChartAt_comp_surjective (hR hQ) hRS (hSub _ hQ)
  have hInjective : Injective (fderiv ℝ S t) := by
    have hInv := isInvertible_mfderivWithin_extChartAt_symm hT
    have hInv' : (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, D) c.symm t).IsInvertible := by
      simpa only [c, modelWithCornersSelf_coe, range_id, mfderivWithin_univ] using hInv
    have hEq : fderiv ℝ S t =
        (mvfderiv 𝓘(ℝ, D) s (c.symm t)).comp (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, D) c.symm t) := by
      ext w
      have h' := mvfderiv_comp_apply t ((hs _).mdifferentiableAt (by simp))
        ((hc t hT).mdifferentiableAt (by simp)) (show TangentSpace 𝓘(ℝ, D) t from w)
      rw [mvfderiv_eq_fderiv] at h'
      exact h'
    rw [hEq]
    exact (hImm (c.symm t)).comp hInv'.injective
  have hNonzero : fderiv ℝ S t v ≠ 0 :=
    fun h0 => hV (hInjective (h0.trans (map_zero _).symm))
  obtain ⟨L, hL, hRank⟩ := affinePerturbation_direction_regular (hH t hT) (hS t hT) hg hNonzero hSub'
  have hZero (w : Par × (D × D)) (hwT : w.2.1 ∈ c.target) (hwU : Q w.1 w.2.1 ∈ U)
      (hwS : r (Q w.1 w.2.1) ∈ d.source)
      (hw : mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) (r ∘ Q w.1) w.2.1 w.2.2 = 0) :
      affinePerturbedDirection H S g w = 0 := by
    have hAt : ContMDiffAt 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ (r ∘ Q w.1) w.2.1 :=
      (hR hwU).comp w.2.1 (hQA w.1 w.2.1 hwT).contMDiffAt
    have hgAt : ContDiffAt ℝ ∞ g (Q w.1 w.2.1) := by
      have hd : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ d (r (Q w.1 w.2.1)) :=
        contMDiffAt_extChartAt' (by simpa [d] using hwS)
      exact (hd.comp _ (hR hwU)).contDiffAt
    rw [← fderiv_affinePerturbedValue_direction ((hH _ hwT).differentiableAt (by simp))
      ((hS _ hwT).differentiableAt (by simp)) (g := g) (A := w.1) (v := w.2.2)
      (hgAt.differentiableAt (by simp))]
    change fderiv ℝ (d ∘ (r ∘ Q w.1)) w.2.1 w.2.2 = 0
    rw [fderiv_extChartAt_comp_eq hAt hwS]
    change mvfderiv 𝓘(ℝ, F) d (r (Q w.1 w.2.1))
      (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) (r ∘ Q w.1) w.2.1 w.2.2) = 0
    rw [hw, map_zero]
  refine ⟨id, affinePerturbedDirection H S g, L, continuousAt_id, hL, hRank,
    hZero z hT hQ hRS hz.2.2.2, ?_⟩
  let J (w : Par × (D × D)) : Par × D := (w.1, w.2.1)
  have hJ : ContinuousAt J z := continuousAt_fst.prodMk (continuous_fst.continuousAt.comp continuousAt_snd)
  have hQcont : ContinuousAt (fun w : Par × D => Q w.1 w.2) (J z) :=
    (contDiffAt_affinePerturbedValue (a := J z) (hH t hT) (hS t hT)).continuousAt
  have hVcont : ContinuousAt (fun w : Par × (D × D) => Q w.1 w.2.1) z := hQcont.comp hJ
  have hRcont : ContinuousAt (fun w : Par × (D × D) => r (Q w.1 w.2.1)) z :=
    ContinuousAt.comp (f := fun w : Par × (D × D) => Q w.1 w.2.1) (g := r) (hR hQ).continuousAt hVcont
  have hDS : ∀ᶠ y in 𝓝 m, y ∈ d.source := by
    simpa only [d, extChartAt_source] using ((chartAt F m).open_source.eventually_mem (mem_chart_source F m))
  have hEv : ∀ᶠ w : Par × (D × D) in 𝓝 z, r (Q w.1 w.2.1) ∈ d.source :=
    hRcont.eventually hDS
  filter_upwards [hEv] with w hwS hw
  exact hZero w hw.1 hw.2.2.1 hwS hw.2.2.2

end

end Uniruledness.AbelianCover
