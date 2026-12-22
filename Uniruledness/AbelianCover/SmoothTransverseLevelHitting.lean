import Uniruledness.AbelianCover.SmoothLocalLevelHitting
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Smooth hitting times on the open set of parameters
whose trajectories hit a level with positive slope. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace P] [ChartedSpace D P] [IsManifold 𝓘(ℝ, D) ∞ P]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev R := Model ℝ

/-- Parameters with a transverse hit of the given level. -/
def transverseLevelHitSet (G S : P × ℝ → ℝ) (b : ℝ) : Set P :=
  {x | ∃ t : ℝ, G (x, t) = b ∧ 0 < S (x, t)}

/-- A nondecreasing function with nonzero derivative at a
point takes that point's value nowhere else. -/
theorem eq_of_monotone_of_hasDerivAt_ne_zero_of_eq {g : ℝ → ℝ} (hMono : Monotone g)
    {s t d : ℝ} (hDer : HasDerivAt g d t) (hd : d ≠ 0) (he : g s = g t) : s = t := by
  by_contra hn
  let A := Icc (min s t) (max s t)
  have ht : t ∈ A := ⟨min_le_right _ _, le_max_right _ _⟩
  have hA : UniqueDiffWithinAt ℝ A t := uniqueDiffOn_Icc (min_lt_max.mpr hn) _ ht
  have hEq (r : ℝ) (hr : r ∈ A) : g r = g t := by
    rcases le_total s t with hst | hts
    · have hr' : r ∈ Icc s t := by simpa [A, min_eq_left hst, max_eq_right hst] using hr
      exact le_antisymm (hMono hr'.2) (he ▸ hMono hr'.1)
    · have hr' : r ∈ Icc t s := by simpa [A, min_eq_right hts, max_eq_left hts] using hr
      exact le_antisymm (he ▸ hMono hr'.2) (hMono hr'.1)
  have hZero := (hasDerivWithinAt_const t A (g t)).congr_of_mem hEq ht
  exact hd (((hDer.hasDerivWithinAt (s := A)).derivWithin hA).symm.trans (hZero.derivWithin hA))

set_option maxHeartbeats 4000000 in
/-- The unique transverse hitting time varies smoothly
without requiring regularity at other points of the level
or a compact trapping band. -/
theorem exists_smooth_hitting_time_on_transverseLevelHitSet
    (G S : P × ℝ → ℝ) (hG : ContMDiff ((Model D).prod R) R ∞ G)
    (hS : Continuous S) (hMono : ∀ x, Monotone (fun t => G (x, t)))
    (hDer : ∀ x t, HasDerivAt (fun u => G (x, u)) (S (x, t)) t) (b : ℝ) :
    let A := transverseLevelHitSet G S b
    IsOpen A ∧ ∃ τ : P → ℝ, ContMDiffOn (Model D) R ∞ τ A ∧
      ∀ x ∈ A, G (x, τ x) = b ∧ 0 < S (x, τ x) ∧
        ∀ t, G (x, t) = b → t = τ x := by
  dsimp only
  let A := transverseLevelHitSet G S b
  have hOpen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨t, ht, hPos⟩
    obtain ⟨U, J, σ, hU, hxU, _, htJ, hσ, hHit, hUnique⟩ :=
      exists_smooth_local_level_hitting_time G hG x t hPos.ne' (hDer x t)
    have hσx : σ x = t := (hUnique x hxU t htJ rfl).symm
    have hD : ContinuousAt (fun y => S (y, σ y)) x :=
      hS.continuousAt.comp (continuousAt_id.prodMk
        (hσ.continuousOn.continuousAt (hU.mem_nhds hxU)))
    have hPos' : ∀ᶠ y in 𝓝 x, 0 < S (y, σ y) := by
      apply hD.eventually (Ioi_mem_nhds _)
      change 0 < S (x, σ x)
      rw [hσx]
      exact hPos
    filter_upwards [hU.eventually_mem hxU, hPos'] with y hy hyPos
    exact ⟨σ y, (hHit y hy).2.trans ht, hyPos⟩
  have hHit (x : P) (hx : x ∈ A) : ∃! t, G (x, t) = b := by
    obtain ⟨t, ht, hPos⟩ := hx
    exact ⟨t, ht, fun s hs =>
      eq_of_monotone_of_hasDerivAt_ne_zero_of_eq (hMono x) (hDer x t) hPos.ne' (hs.trans ht.symm)⟩
  have hTrans (x : P) (hx : x ∈ A) (t : ℝ) (ht : G (x, t) = b) : 0 < S (x, t) := by
    have hUnique := hHit x hx
    obtain ⟨u, hu, hPos⟩ := hx
    exact (hUnique.unique hu ht) ▸ hPos
  obtain ⟨τ, hτ, hτHit⟩ := exists_smooth_level_hitting_time_of_unique G hG b hOpen hHit
    (fun x hx t ht => ⟨_, (hTrans x hx t ht).ne', hDer x t⟩)
  exact ⟨hOpen, τ, hτ, fun x hx =>
    ⟨hτHit x hx, hTrans x hx _ (hτHit x hx), fun t ht => (hHit x hx).unique ht (hτHit x hx)⟩⟩

end

end Uniruledness.AbelianCover
