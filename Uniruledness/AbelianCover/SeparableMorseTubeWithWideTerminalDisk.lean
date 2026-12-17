import Uniruledness.AbelianCover.CompactMorseChartPieceGluing
import Uniruledness.AbelianCover.ExtendedSeparableTubeOfUniqueMorseConnection
import Mathlib.Topology.MetricSpace.Thickening

/-! A transverse terminal disk and a central orbit arc can be
included in one separable chart when their smaller chart germs match. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev R := J ℝ

variable {E V D : Type*} {M : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [T2Space M] [ChartedSpace D M] [IsManifold (J D) ∞ M]

set_option maxHeartbeats 8900000 in
/-- A separable chart can keep both the full central arc and the
negative terminal disk. A rectangular region of the full negative
radius survives near the terminal point. -/
theorem exists_separable_morse_tube_with_wide_terminal_disk
    (f : M → ℝ) (hf : ContMDiff (J D) R ∞ f) (p q : M) (hpq : f p < f q)
    {l u r : ℝ} (hl : l < 0) (hu : 1 < u) (_hr : 0 ≤ r)
    (P Q : OpenPartialHomeomorph (ℝ × (E × V)) M)
    (hP : ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ P P.source)
    (hPi : ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ P.symm P.target)
    (hQ : ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ Q Q.source)
    (hQi : ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ Q.symm Q.target)
    (hPS : Icc l u ×ˢ ({0} : Set (E × V)) ⊆ P.source)
    (hQS : ({1} : Set ℝ) ×ˢ (closedBall (0 : E) r ×ˢ ({0} : Set V)) ⊆ Q.source)
    (hp : P (0, 0) = p) (hq : P (1, 0) = q)
    (hMatch : (P : ℝ × (E × V) → M) =ᶠ[𝓝 ((1 : ℝ), 0)] Q)
    (hSeparate : ∀ t ∈ Icc l u, ∀ v ∈ closedBall (0 : E) r,
      P (t, 0) = Q (1, (v, 0)) → v = 0) :
    let H := extendedConnectingOrbitHeight (f p) (f q) 1
    (∀ z ∈ P.source, f (P z) = H z.1 + quadraticMorseFunction z.2) →
    (∀ z ∈ Q.source, f (Q z) = H z.1 + quadraticMorseFunction z.2) →
    ∃ S : OpenPartialHomeomorph (ℝ × (E × V)) M,
      ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ S S.source ∧
      ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ S.symm S.target ∧
      (∀ z ∈ S.source, f (S z) = H z.1 + quadraticMorseFunction z.2) ∧
      (∀ t ∈ Icc l u, (t, (0 : E × V)) ∈ S.source ∧ S (t, 0) = P (t, 0)) ∧
      (∀ v ∈ closedBall (0 : E) r, (1, (v, (0 : V))) ∈ S.source ∧ S (1, (v, 0)) = Q (1, (v, 0))) ∧
      {y ∈ S.target | mfderiv (J D) R f y = 0} = {p, q} ∧
      ∃ ε > 0, ∃ δ > 0,
        Icc l u ×ˢ ball (0 : E × V) ε ⊆ S.source ∧
        closedBall (1 : ℝ) δ ×ˢ (closedBall (0 : E) r ×ˢ closedBall (0 : V) δ) ⊆ S.source := by
  dsimp only
  intro hPH hQH
  let H := extendedConnectingOrbitHeight (f p) (f q) 1
  let A := Icc l u ×ˢ ({0} : Set (E × V))
  let B := ({1} : Set ℝ) ×ˢ (closedBall (0 : E) r ×ˢ ({0} : Set V))
  have hA : IsCompact A := isCompact_Icc.prod isCompact_singleton
  have hB : IsCompact B := isCompact_singleton.prod ((isCompact_closedBall _ _).prod isCompact_singleton)
  have hAgree (z : ℝ × (E × V)) (hz : z ∈ A ∩ B) :
      (P : ℝ × (E × V) → M) =ᶠ[𝓝 z] Q := by
    have he : z = (1, 0) := Prod.ext (mem_singleton_iff.mp hz.2.1) (mem_singleton_iff.mp hz.1.2)
    rwa [he]
  have hCoincidence (x : ℝ × (E × V)) (hx : x ∈ A) (y : ℝ × (E × V)) (hy : y ∈ B)
      (he : P x = Q y) : x = y := by
    have hX : x = (x.1, 0) := Prod.ext rfl (mem_singleton_iff.mp hx.2)
    have hY : y = (1, (y.2.1, 0)) := Prod.ext (mem_singleton_iff.mp hy.1)
      (Prod.ext rfl (mem_singleton_iff.mp hy.2.2))
    rw [hX, hY] at he
    have hy₀ := hSeparate x.1 hx.1 y.2.1 hy.2.1 he
    have hy' : y = (1, 0) := hY.trans (by rw [hy₀]; rfl)
    have hP1 : (1, (0 : E × V)) ∈ P.source := hPS ⟨⟨hl.le.trans zero_le_one, hu.le⟩, mem_singleton _⟩
    have hx' : P x = P (1, 0) := by
      rw [hy₀] at he
      change P (x.1, 0) = Q (1, 0) at he
      exact (congrArg P hX).trans (he.trans hMatch.eq_of_nhds.symm)
    exact (P.injOn (hPS hx) hP1 hx').trans hy'.symm
  obtain ⟨S, hS, hSm, hSi, hSA, hSB, hPiece⟩ :=
    exists_smooth_chart_gluing_two_compact_pieces P Q hA hB hPS hQS hP hPi hQ hQi hAgree hCoincidence
  have hHeight (z : ℝ × (E × V)) (hz : z ∈ S.source) :
      f (S z) = H z.1 + quadraticMorseFunction z.2 := by
    rcases hPiece z hz with ⟨hSrc, he⟩ | ⟨hSrc, he⟩
    · exact (congrArg f he).trans (hPH z hSrc)
    · exact (congrArg f he).trans (hQH z hSrc)
  have hAxis (t : ℝ) (ht : t ∈ Icc l u) : (t, (0 : E × V)) ∈ S.source ∧ S (t, 0) = P (t, 0) := by
    have hx : (t, (0 : E × V)) ∈ A := ⟨ht, mem_singleton _⟩
    exact ⟨hS (Or.inl hx), (hSA _ hx).eq_of_nhds⟩
  have hDisk (v : E) (hv : v ∈ closedBall 0 r) :
      (1, (v, (0 : V))) ∈ S.source ∧ S (1, (v, 0)) = Q (1, (v, 0)) := by
    have hx : (1, (v, (0 : V))) ∈ B := ⟨mem_singleton _, hv, mem_singleton _⟩
    exact ⟨hS (Or.inr hx), (hSB _ hx).eq_of_nhds⟩
  have h₀ := hAxis 0 ⟨hl.le, zero_le_one.trans hu.le⟩
  have h₁ := hAxis 1 ⟨hl.le.trans zero_le_one, hu.le⟩
  have hCrit := critical_set_in_separable_two_critical_point_tube hf H
    ((contDiff_extendedConnectingOrbitHeight hpq.le 1).differentiable (by simp))
    (deriv_extendedConnectingOrbitHeight_eq_zero_iff hpq zero_lt_one)
    S hSm hSi h₀.1 h₁.1 (h₀.2.trans hp) (h₁.2.trans hq) hHeight
  obtain ⟨ε, hε, hEps⟩ := hA.exists_cthickening_subset_open S.open_source (fun _ hz => hS (Or.inl hz))
  obtain ⟨δ, hδ, hDelta⟩ := hB.exists_cthickening_subset_open S.open_source (fun _ hz => hS (Or.inr hz))
  refine ⟨S, hSm, hSi, hHeight, hAxis, hDisk, hCrit, ε, hε, δ, hδ, ?_, ?_⟩
  · rintro ⟨t, w⟩ ⟨ht, hw⟩
    apply hEps
    apply mem_cthickening_of_dist_le (t, w) (t, 0) ε A ⟨ht, mem_singleton _⟩
    change max (dist t t) (dist w 0) ≤ ε
    simpa only [dist_self, max_eq_right dist_nonneg] using (mem_ball.mp hw).le
  · rintro ⟨t, v, w⟩ ⟨ht, hv, hw⟩
    apply hDelta
    apply mem_cthickening_of_dist_le (t, (v, w)) (1, (v, 0)) δ B ⟨mem_singleton _, hv, mem_singleton _⟩
    simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, max_le_iff] using
      And.intro (mem_closedBall.mp ht) (mem_closedBall.mp hw)

end

end Uniruledness.AbelianCover
