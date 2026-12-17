import Uniruledness.AbelianCover.GradientFlowAgreementOnHeightIntervals
import Mathlib.Data.Finset.Max

/-! Perturb a compactly supported gradient-like flow at
finitely many critical points, in order of increasing
height, while retaining the perturbations at lower points. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := 𝓘(ℝ, ℝ)

/-- A compactly supported smooth field and its
globally height-nondecreasing flow. -/
structure CompactGradientLikeFlow (f : M → ℝ) where
  field : ∀ x : M, TangentSpace (Model D) x
  flow : M × ℝ → M
  support : Set M
  compact_support : IsCompact support
  zero_off_support : ∀ x ∉ support, field x = 0
  smooth_field : ContMDiff (Model D) ((Model D).prod (Model D)) ∞
    (fun y => TotalSpace.mk' D y (field y))
  smooth_flow : ContMDiff ((Model D).prod R) (Model D) ∞ flow
  flow_zero : ∀ x, flow (x, 0) = x
  integral_curve : ∀ x, IsMIntegralCurve (I := Model D) (fun t => flow (x, t)) field
  flow_add : ∀ x s t, flow (x, s + t) = flow (flow (x, s), t)
  nonnegative_height : ∀ x, (0 : ℝ) ≤ mfderiv (Model D) R f x (field x)

/-- The two endpoints of a connecting orbit for a
gradient-like flow. -/
def CompactGradientLikeFlow.connects {f : M → ℝ}
    (A : CompactGradientLikeFlow (D := D) f) (p q : M) : Prop :=
  ∃ x, Tendsto (fun t => A.flow (x, t)) atBot (𝓝 p) ∧
    Tendsto (fun t => A.flow (x, t)) atTop (𝓝 q)

set_option maxHeartbeats 6500000 in
/-- If one can remove all connections into the current
critical point from lower points without changing orbits
converging to lower points, one can remove all ascending
connections among a finite set of critical points. -/
theorem exists_compactGradientLikeFlow_without_connections_of_local_perturbations
    (f : M → ℝ) {Q : Type} [Finite Q] (p : Q → M) (hp : Injective (f ∘ p))
    (adm : CompactGradientLikeFlow (D := D) f → Prop)
    (A : CompactGradientLikeFlow (D := D) f) (hA : adm A)
    (step : ∀ (G : CompactGradientLikeFlow (D := D) f), adm G → ∀ q : Q,
      ∃ H : CompactGradientLikeFlow (D := D) f, adm H ∧
        (∀ r : Q, f (p r) < f (p q) → ¬ H.connects (p r) (p q)) ∧
        ∀ r : Q, f (p r) < f (p q) → ∀ s : Q,
          H.connects (p s) (p r) → G.connects (p s) (p r)) :
    ∃ G : CompactGradientLikeFlow (D := D) f, adm G ∧
      ∀ r q : Q, f (p r) < f (p q) → ¬ G.connects (p r) (p q) := by
  classical
  let := Fintype.ofFinite Q
  have hIter (s : Finset Q) : ∃ G : CompactGradientLikeFlow (D := D) f, adm G ∧
      ∀ r q : Q, q ∈ s → f (p r) < f (p q) → ¬ G.connects (p r) (p q) := by
    refine Finset.strongInductionOn s ?_
    intro s ih
    by_cases hs : s.Nonempty
    · let b := (s.image (f ∘ p)).max' (hs.image _)
      have hB := (s.image (f ∘ p)).isGreatest_max' (hs.image _)
      have hb : b ∈ s.image (f ∘ p) := hB.1
      obtain ⟨q, hq, hqB⟩ := Finset.mem_image.mp hb
      let t := s.filter (fun r => f (p r) < b)
      have hts : t ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
        intro h
        have hlt := (Finset.mem_filter.mp (h.symm ▸ hq)).2
        exact hlt.not_ge hqB.ge
      obtain ⟨G, hG, hDone⟩ := ih t hts
      have hTop (r : Q) (hr : r ∈ s) : f (p r) ≤ b := hB.2 (Finset.mem_image_of_mem _ hr)
      obtain ⟨H, hH, hClean, hStay⟩ := step G hG q
      refine ⟨H, hH, fun r v hv hrv hCon => ?_⟩
      rcases (hTop v hv).lt_or_eq with hl | he
      · exact hDone r v (Finset.mem_filter.mpr ⟨hv, hl⟩) hrv
          (hStay v (hl.trans_eq hqB.symm) r hCon)
      · have hvq : v = q := hp (he.trans hqB.symm)
        subst v
        exact hClean r hrv hCon
    · exact ⟨A, hA, fun _ _ h => (hs ⟨_, h⟩).elim⟩
  obtain ⟨G, hG, hAll⟩ := hIter Finset.univ
  exact ⟨G, hG, fun r q => hAll r q (Finset.mem_univ q)⟩

end

end Uniruledness.AbelianCover
