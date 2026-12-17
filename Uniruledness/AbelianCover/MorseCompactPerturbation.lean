import Uniruledness.AbelianCover.MorseRegularityParameterStability
import Uniruledness.AbelianCover.MorseHessianChangeCoordinates

/-! Perturb a smooth height function on a compact set by finitely
many cutoff chart perturbations, keeping it fixed outside a
prescribed open set. -/

namespace Uniruledness.AbelianCover

open Filter Function Matrix Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev J (n : ℕ) := 𝓘(ℝ, V n)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (V n) M] [IsManifold (J n) ∞ M]

/-- Nondegeneracy of critical points on a chart subset, expressed
using the single fixed chart. -/
def chartCriticalPointsNondegenerate (f : M → ℝ) (p : M) (K : Set M) : Prop :=
  ∀ x ∈ K,
    let c := chartAt (V n) p
    let g := f ∘ c.symm
    fderiv ℝ g (c x) = 0 → IsUnit (morseHessianMatrix g (c x)).det

/-- The linear perturbation gives nondegenerate critical points in
its own chart and may be chosen from any neighborhood of zero. -/
theorem exists_chart_cutoff_parameter_nondegenerate
    {f : M → ℝ} (hf : ContMDiff (J n) 𝓘(ℝ, ℝ) ∞ f)
    {P : M → V n} (p : M) {K U : Set M}
    (hU : IsOpen U) (hKU : K ⊆ U) (hUChart : U ⊆ (chartAt (V n) p).source)
    (hP : EqOn P (chartAt (V n) p) U) {S : Set (V n)} (hS : S ∈ 𝓝 (0 : V n)) :
    ∃ a ∈ S, chartCriticalPointsNondegenerate (n := n) (fun y => f y - a ⬝ᵥ P y) p K := by
  let c := chartAt (V n) p
  let W := c '' U
  have hW : IsOpen W := c.isOpen_image_of_subset_source hU hUChart
  have hWT : W ⊆ c.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact c.map_source (hUChart hz)
  have hF : ContDiffOn ℝ 2 (f ∘ c.symm) W :=
    (contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_chart_symm.mono hWT))).of_le (by simp)
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨a, ha, hMorse⟩ := exists_small_linear_perturbation_nondegenerate_critical_points hW hF hε
  refine ⟨a, hBall ha, ?_⟩
  intro x hx
  have hxW : c x ∈ W := mem_image_of_mem c (hKU hx)
  have hGerm : ((fun y => f y - a ⬝ᵥ P y) ∘ c.symm) =ᶠ[𝓝 (c x)]
      (fun z => f (c.symm z) - a ⬝ᵥ z) := by
    filter_upwards [hW.mem_nhds hxW] with z hz
    obtain ⟨y, hy, rfl⟩ := hz
    change f (c.symm (c y)) - a ⬝ᵥ P (c.symm (c y)) = f (c.symm (c y)) - a ⬝ᵥ c y
    rw [c.left_inv (hUChart hy), hP hy]
  let g := (fun y => f y - a ⬝ᵥ P y) ∘ c.symm
  change fderiv ℝ g (c x) = 0 → IsUnit (morseHessianMatrix g (c x)).det
  intro hc
  exact (morseHessianMatrix_congr_of_eventuallyEq hGerm).symm ▸
    hMorse (c x) hxW (hGerm.fderiv_eq.symm.trans hc)

set_option maxHeartbeats 4200000 in
/-- Perturb a compact subset to make the critical points there
nondegenerate while preserving regularity on a second compact set
and keeping the height fixed outside the prescribed open region. -/
theorem exists_smooth_morse_perturbation_preserving_compact_regular
    [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
    {f : M → ℝ} (hf : ContMDiff (J n) 𝓘(ℝ, ℝ) ∞ f)
    {K L G : Set M} (hK : IsCompact K) (hL : IsCompact L) (hG : IsOpen G) (hKG : K ⊆ G)
    (hRegular : ∀ x ∈ L, mfderiv (J n) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ g : M → ℝ, ContMDiff (J n) 𝓘(ℝ, ℝ) ∞ g ∧ EqOn g f Gᶜ ∧
      (∀ x ∈ L, mfderiv (J n) 𝓘(ℝ, ℝ) g x ≠ 0) ∧
      ∀ x ∈ K, ∃ p : M, x ∈ (chartAt (V n) p).source ∧
        chartCriticalPointsNondegenerate (n := n) g p {x} := by
  classical
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (V n) M
  let c (p : K) := chartAt (V n) p.val
  have hPatch (p : K) : ∃ A : Set M, IsCompact A ∧ p.val ∈ interior A ∧ A ⊆ G ∩ (c p).source :=
    exists_compact_subset (hG.inter (c p).open_source) ⟨hKG p.property, mem_chart_source _ _⟩
  choose A hAc hAp hAG using hPatch
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun p : K => interior (A p)) (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hAp ⟨x, hx⟩⟩)
  have hIterate (t : Finset K) :
      ∃ g : M → ℝ, ContMDiff (J n) 𝓘(ℝ, ℝ) ∞ g ∧ EqOn g f Gᶜ ∧
        (∀ x ∈ L, mfderiv (J n) 𝓘(ℝ, ℝ) g x ≠ 0) ∧
        ∀ p ∈ t, chartCriticalPointsNondegenerate (n := n) g p.val (A p) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨f, hf, fun _ _ => rfl, hRegular, fun p hp => (Finset.notMem_empty p hp).elim⟩
    | @insert p t _ ih =>
      obtain ⟨g, hg, hEq, hReg, hNondeg⟩ := ih
      obtain ⟨P, U, hP, hU, hKU, hSub, hPChart, hZero⟩ :=
        exists_smooth_cutoff_coordinate_map p.val (hAc p) hG (hAG p)
      let g' (a : V n) (y : M) := g y - a ⬝ᵥ P y
      have hKeep : ∀ᶠ a : V n in 𝓝 (0 : V n), ∀ q ∈ t,
          chartCriticalPointsNondegenerate (n := n) (g' a) q.val (A q) := by
        rw [eventually_all_finset]
        intro q hq
        exact eventually_cutoff_perturbation_nondegenerate_in_chart hg hP q.val (hAc q)
          (fun _ hx => (hAG q hx).2) (hNondeg q hq)
      have hJoint := contMDiff_parameterized_cutoff_perturbation hg hP
      have hAtZero : g' 0 = g := by ext x; simp [g']
      have hRegZero : ∀ x ∈ L, mfderiv (J n) 𝓘(ℝ, ℝ) (g' 0) x ≠ 0 := hAtZero.symm ▸ hReg
      have hKeepRegular : ∀ᶠ a in 𝓝 (0 : V n), ∀ x ∈ L, mfderiv (J n) 𝓘(ℝ, ℝ) (g' a) x ≠ 0 :=
        eventually_mfderiv_ne_zero_on_compact_parameter_family (F := g') hJoint hL hRegZero
      obtain ⟨a, ha, hNew⟩ :=
        exists_chart_cutoff_parameter_nondegenerate hg p.val hU hKU
          (fun _ hx => (hSub hx).2) hPChart (hKeep.and hKeepRegular)
      refine ⟨g' a, ?_, ?_, ha.2, ?_⟩
      · exact (contMDiff_parameterized_cutoff_perturbation hg hP).comp
          (contMDiff_const.prodMk contMDiff_id)
      · intro y hy
        change g y - a ⬝ᵥ P y = f y
        rw [hZero y hy, dotProduct_zero, sub_zero, hEq hy]
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact hNew
        · exact ha.1 q hq'
  obtain ⟨g, hg, hEq, hReg, hNondeg⟩ := hIterate s
  refine ⟨g, hg, hEq, hReg, ?_⟩
  intro x hx
  obtain ⟨p, hp⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hps, hA⟩ := mem_iUnion.mp hp
  have hAx := interior_subset hA
  exact ⟨p.val, (hAG p hAx).2, fun y hy => (show y = x from hy) ▸ hNondeg p hps x hAx⟩

/-- A relative smooth perturbation makes critical points on the
compact set nondegenerate in a chart through each point. -/
theorem exists_smooth_morse_perturbation_on_compact_subset
    [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
    {f : M → ℝ} (hf : ContMDiff (J n) 𝓘(ℝ, ℝ) ∞ f)
    {K G : Set M} (hK : IsCompact K) (hG : IsOpen G) (hKG : K ⊆ G) :
    ∃ g : M → ℝ, ContMDiff (J n) 𝓘(ℝ, ℝ) ∞ g ∧ EqOn g f Gᶜ ∧
      ∀ x ∈ K, ∃ p : M, x ∈ (chartAt (V n) p).source ∧
        chartCriticalPointsNondegenerate (n := n) g p {x} := by
  obtain ⟨g, hg, hEq, _, hMorse⟩ :=
    exists_smooth_morse_perturbation_preserving_compact_regular hf hK isCompact_empty hG hKG
      (fun _ hx => hx.elim)
  exact ⟨g, hg, hEq, hMorse⟩

end

end Uniruledness.AbelianCover
