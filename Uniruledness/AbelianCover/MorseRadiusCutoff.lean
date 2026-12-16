import Uniruledness.AbelianCover.QuadraticMorseHeightField
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A smooth intrinsic cutoff that keeps the exact radial Morse collars. -/

namespace Uniruledness.AbelianCover

open Filter Metric Set Function
open scoped ContDiff Manifold Topology

noncomputable section

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev Model (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
/-- The squared radius in a Morse chart is smooth on its open domain. -/
theorem quadraticMorseSquaredRadius_contDiff :
    ContDiff ℝ ∞ (quadraticMorseSquaredRadius (E := F) (V := H)) :=
  ((contDiff_norm_sq ℝ (E := F)).comp contDiff_fst).add
    ((contDiff_norm_sq ℝ (E := H)).comp contDiff_snd)

omit [InnerProductSpace ℝ F] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
theorem quadraticMorseClosedRadius_subset_ball {r R : ℝ} (hr : 0 < r) (hR : R < r ^ 2) :
    {w : F × H | quadraticMorseSquaredRadius w ≤ R} ⊆ ball (0 : F × H) r := by
  intro w hw
  have hw' : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 ≤ R := hw
  have h1 : ‖w.1‖ < r := by
    by_contra! h
    have hh := (sq_le_sq₀ hr.le (norm_nonneg _)).mpr h
    linarith [sq_nonneg ‖w.2‖]
  have h2 : ‖w.2‖ < r := by
    by_contra! h
    have hh := (sq_le_sq₀ hr.le (norm_nonneg _)).mpr h
    linarith [sq_nonneg ‖w.1‖]
  rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
  exact ⟨h1, h2⟩

set_option maxHeartbeats 4000000 in
/-- Extend the radial Morse coordinate to the ambient manifold while
keeping every sublevel below the outer cutoff exactly equal to the
corresponding sublevel in the chart. -/
theorem exists_smoothMorseRadiusCutoff_constant_outside (e : OpenPartialHomeomorph M (F × H))
    (he : ContMDiffOn (Model E) (Model (F × H)) ∞ e e.source)
    {r R : ℝ} (hr : 0 < r) (hR : R < r ^ 2) (hChart : ball (0 : F × H) r ⊆ e.target) :
    ∃ ρ : M → ℝ, ContMDiff (Model E) (Model ℝ) ∞ ρ ∧
      (∀ x ∈ e.source, quadraticMorseSquaredRadius (e x) ≤ R → ρ x = quadraticMorseSquaredRadius (e x)) ∧
      (∀ x, ρ x < R → x ∈ e.source ∧ ρ x = quadraticMorseSquaredRadius (e x)) ∧
      EqOn ρ (fun _ => R) e.sourceᶜ := by
  let P := (quadraticMorseSquaredRadius (E := F) (V := H))
  let S := {z : F × H | P z ≤ R}
  have hS : IsClosed S := isClosed_le quadraticMorseSquaredRadius_contDiff.continuous continuous_const
  have hSball : S ⊆ ball (0 : F × H) r := quadraticMorseClosedRadius_subset_ball hr hR
  have hST : S ⊆ e.target := hSball.trans hChart
  have hScompact : IsCompact S :=
    (isCompact_closedBall (0 : F × H) r).of_isClosed_subset hS (hSball.trans ball_subset_closedBall)
  let K := e.symm '' S
  have hK : IsCompact K := hScompact.image_of_continuousOn (e.continuousOn_symm.mono hST)
  have hKS : K ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hST hz)
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨O, hO, hKO, hOS, _⟩ := exists_open_between_and_isCompact_closure hK e.open_source hKS
  obtain ⟨χ, hχ, hRange, hSupp, hOne⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (I := Model E) (n := ⊤) hO hK.isClosed hKO
  let H₀ (x : M) := χ x * (P (e x) - R)
  let ρ (x : M) := R + H₀ x
  have hOSupp : tsupport χ ⊆ e.source := by
    change closure (support χ) ⊆ e.source
    rwa [hSupp]
  have hSm₀ : ContMDiff (Model E) (Model ℝ) ∞ H₀ := by
    intro x
    by_cases hx : x ∈ e.source
    · have hP : ContMDiffAt (Model E) (Model ℝ) ∞ (P ∘ e) x :=
        quadraticMorseSquaredRadius_contDiff.contMDiff.contMDiffAt.comp x (he.contMDiffAt (e.open_source.mem_nhds hx))
      exact (hχ x).mul (hP.sub contMDiffAt_const)
    · have hN : x ∉ tsupport χ := fun h => hx (hOSupp h)
      apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hOpen : IsOpen (tsupport χ)ᶜ := isClosed_closure.isOpen_compl
      filter_upwards [hOpen.mem_nhds hN] with y hy
      have hχ₀ : χ y = 0 := notMem_support.mp fun hh => (show y ∉ tsupport χ from hy) (subset_closure hh)
      simp [H₀, hχ₀]
  refine ⟨ρ, contMDiff_const.add hSm₀, ?_, ?_, ?_⟩
  · intro x hx hR'
    have hKx : x ∈ K := ⟨e x, hR', e.left_inv hx⟩
    have h1 := (hOne x).mp hKx
    change R + χ x * (P (e x) - R) = _
    rw [h1, one_mul]
    ring
  · intro x hx
    have hNonzero : χ x ≠ 0 := by
      intro h
      have hEq : ρ x = R := by simp [ρ, H₀, h]
      exact hx.ne hEq
    have hO₀ : x ∈ O := hSupp ▸ hNonzero
    have hE : x ∈ e.source := hOS (subset_closure hO₀)
    refine ⟨hE, ?_⟩
    have hP : P (e x) ≤ R := by
      by_contra! h
      have h₀ : 0 ≤ χ x := (hRange (mem_range_self x)).1
      have hh := mul_nonneg h₀ (sub_nonneg.mpr h.le)
      change R + χ x * (P (e x) - R) < R at hx
      linarith
    have hKx : x ∈ K := ⟨e x, hP, e.left_inv hE⟩
    change R + χ x * (P (e x) - R) = _
    rw [(hOne x).mp hKx, one_mul]
    ring


  · intro x hx
    have hNonzero : χ x = 0 := notMem_support.mp (fun h => hx (hOSupp (subset_closure h)))
    simp [ρ, H₀, hNonzero]

/-- Extend the Morse radial coordinate while keeping its smaller
radial regions inside the chart. -/
theorem exists_smoothMorseRadiusCutoff (e : OpenPartialHomeomorph M (F × H))
    (he : ContMDiffOn (Model E) (Model (F × H)) ∞ e e.source)
    {r R : ℝ} (hr : 0 < r) (hR : R < r ^ 2) (hChart : ball (0 : F × H) r ⊆ e.target) :
    ∃ ρ : M → ℝ, ContMDiff (Model E) (Model ℝ) ∞ ρ ∧
      (∀ x ∈ e.source, quadraticMorseSquaredRadius (e x) ≤ R → ρ x = quadraticMorseSquaredRadius (e x)) ∧
      ∀ x, ρ x < R → x ∈ e.source ∧ ρ x = quadraticMorseSquaredRadius (e x) := by
  obtain ⟨ρ, hρ, hExact, hInside, _⟩ := exists_smoothMorseRadiusCutoff_constant_outside e he hr hR hChart
  exact ⟨ρ, hρ, hExact, hInside⟩

end

end Uniruledness.AbelianCover
