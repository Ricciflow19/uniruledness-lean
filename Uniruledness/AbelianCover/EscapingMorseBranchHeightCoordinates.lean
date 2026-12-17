import Uniruledness.AbelianCover.RegularOrbitSegmentHeightParametrization
import Uniruledness.AbelianCover.UniqueMorseConnectionOppositeEnds
import Uniruledness.AbelianCover.AdjacentMorseCriticalValueBand

/-! Heights give smooth coordinates on the two opposite
branches, including across the opposite critical values. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {D M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev R := Model ℝ

/-- A point on an orbit can be recovered from its height
throughout the coordinate interval. -/
def IsOrbitHeightCoordinateOn (f : M → ℝ) (Φ : M × ℝ → M) (x : M)
    (A : Set ℝ) (γ : ℝ → M) : Prop :=
  ContMDiffOn R (Model D) ∞ γ A ∧
  InjOn γ A ∧
  (∀ r ∈ A, (∃ t, γ r = Φ (x, t)) ∧ f (γ r) = r) ∧
  ∀ t, f (Φ (x, t)) ∈ A → γ (f (Φ (x, t))) = Φ (x, t)

set_option maxHeartbeats 4200000 in
/-- Opposite escaping branches can be smoothly parametrized
across the critical height of the other endpoint. Only
positivity along the branches is needed, since the endpoints
themselves are fixed points of the flow. -/
theorem exists_height_coordinates_of_escaping_morse_branches
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := Model D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (Model D) R f y (W y))
    {p q y₀ y₁ : M} (hpq : f p < f q)
    (hFixedP : ∀ t, Φ (p, t) = p) (hFixedQ : ∀ t, Φ (q, t) = q)
    {η : ℝ} (hη : 0 < η)
    (hPos : ∀ y, f y ∈ Icc (f p - η) (f q + η) → y ≠ p → y ≠ q →
      (0 : ℝ) < mfderiv (Model D) R f y (W y))
    (hLim₀ : Tendsto (fun t => Φ (y₀, t)) atBot (𝓝 p))
    (hLim₁ : Tendsto (fun t => Φ (y₁, t)) atTop (𝓝 q))
    (hEscape₀ : ∃ t, f q < f (Φ (y₀, t))) (hEscape₁ : ∃ t, f (Φ (y₁, t)) < f p) :
    ∃ a ∈ Ioo (f p - η) (f p), ∃ b ∈ Ioo (f q) (f q + η), ∃ γ₀ γ₁ : ℝ → M,
      IsOrbitHeightCoordinateOn (D := D) f Φ y₀ (Ioo (f p) b) γ₀ ∧
      IsOrbitHeightCoordinateOn (D := D) f Φ y₁ (Ioo a (f q)) γ₁ := by
  obtain ⟨t₀, ht₀⟩ := hEscape₀
  obtain ⟨t₁, ht₁⟩ := hEscape₁
  let a := (max (f p - η) (f (Φ (y₁, t₁))) + f p) / 2
  let b := (min (f q + η) (f (Φ (y₀, t₀))) + f q) / 2
  have hMax : max (f p - η) (f (Φ (y₁, t₁))) < f p := max_lt (sub_lt_self _ hη) ht₁
  have hMin : f q < min (f q + η) (f (Φ (y₀, t₀))) :=
    lt_min (lt_add_of_pos_right _ hη) ht₀
  have ha : a ∈ Ioo (f p - η) (f p) := by
    dsimp [a]
    exact ⟨by linarith [le_max_left (f p - η) (f (Φ (y₁, t₁)))], by linarith⟩
  have hb : b ∈ Ioo (f q) (f q + η) := by
    dsimp [b]
    exact ⟨by linarith, by linarith [min_le_left (f q + η) (f (Φ (y₀, t₀)))]⟩
  have ha' : f (Φ (y₁, t₁)) < a := by
    dsimp [a]
    linarith [le_max_right (f p - η) (f (Φ (y₁, t₁)))]
  have hb' : b < f (Φ (y₀, t₀)) := by
    dsimp [b]
    linarith [min_le_right (f q + η) (f (Φ (y₀, t₀)))]
  have hHit {x z : M} (hFixed : ∀ t, Φ (z, t) = z) {t : ℝ} (h : Φ (x, t) = z) : x = z := by
    calc
      x = Φ (x, t + -t) := by rw [add_neg_cancel, hZero]
      _ = Φ (Φ (x, t), -t) := hAdd x t (-t)
      _ = z := by rw [h, hFixed]
  have hAvoid₀ (t : ℝ) : Φ (y₀, t) ≠ p ∧ Φ (y₀, t) ≠ q := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hHit hFixedP h, hFixedP] at ht₀
      exact hpq.not_gt ht₀
    · rw [hHit hFixedQ h, hFixedQ] at ht₀
      exact (lt_irrefl _) ht₀
  have hAvoid₁ (t : ℝ) : Φ (y₁, t) ≠ p ∧ Φ (y₁, t) ≠ q := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hHit hFixedP h, hFixedP] at ht₁
      exact (lt_irrefl _) ht₁
    · rw [hHit hFixedQ h, hFixedQ] at ht₁
      exact hpq.not_gt ht₁
  have hLower : Tendsto (fun t => f (Φ (y₀, t))) atBot (𝓝 (f p)) :=
    hf.continuous.continuousAt.tendsto.comp hLim₀
  have hUpper : Tendsto (fun t => f (Φ (y₁, t))) atTop (𝓝 (f q)) :=
    hf.continuous.continuousAt.tendsto.comp hLim₁
  have hBrackets₀ (r : ℝ) (hr : r ∈ Ioo (f p) b) :
      ∃ s t, f (Φ (y₀, s)) < r ∧ r < f (Φ (y₀, t)) := by
    obtain ⟨s, hs⟩ := (hLower.eventually_lt_const hr.1).exists
    exact ⟨s, t₀, hs, hr.2.trans hb'⟩
  have hBrackets₁ (r : ℝ) (hr : r ∈ Ioo a (f q)) :
      ∃ s t, f (Φ (y₁, s)) < r ∧ r < f (Φ (y₁, t)) := by
    obtain ⟨t, ht⟩ := (hUpper.eventually_const_lt hr.2).exists
    exact ⟨t₁, t, ha'.trans hr.1, ht⟩
  obtain ⟨τ₀, γ₀, _, hγ₀, hi₀, hs₀, hInv₀⟩ :=
    exists_smooth_orbit_height_parametrization_of_brackets f hf W Φ hΦ y₀ hFlow hNonneg
      (fun t ht => hPos _ ⟨(sub_le_self _ hη.le).trans ht.1.le, ht.2.le.trans hb.2.le⟩
        (hAvoid₀ t).1 (hAvoid₀ t).2) hBrackets₀
  obtain ⟨τ₁, γ₁, _, hγ₁, hi₁, hs₁, hInv₁⟩ :=
    exists_smooth_orbit_height_parametrization_of_brackets f hf W Φ hΦ y₁ hFlow hNonneg
      (fun t ht => hPos _ ⟨ha.1.le.trans ht.1.le, ht.2.le.trans (le_add_of_nonneg_right hη.le)⟩
        (hAvoid₁ t).1 (hAvoid₁ t).2) hBrackets₁
  exact ⟨a, ha, b, hb, γ₀, γ₁,
    ⟨hγ₀, hi₀, fun r hr => ⟨⟨τ₀ r, (hs₀ r hr).1⟩, (hs₀ r hr).2⟩, fun t ht => (hInv₀ t ht).2⟩,
    ⟨hγ₁, hi₁, fun r hr => ⟨⟨τ₁ r, (hs₁ r hr).1⟩, (hs₁ r hr).2⟩, fun t ht => (hInv₁ t ht).2⟩⟩

/-- Two orbits with an intersection have the same image. -/
theorem orbit_range_eq_of_common_point (Φ : M × ℝ → M)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    {x y : M} {s t : ℝ} (h : Φ (x, s) = Φ (y, t)) :
    range (fun u => Φ (x, u)) = range (fun u => Φ (y, u)) := by
  have hSubset {a b : M} {v w : ℝ} (he : Φ (a, v) = Φ (b, w)) :
      range (fun u => Φ (a, u)) ⊆ range (fun u => Φ (b, u)) := by
    rintro _ ⟨u, rfl⟩
    refine ⟨w + (u - v), ?_⟩
    change Φ (b, w + (u - v)) = Φ (a, u)
    rw [hAdd, ← he, ← hAdd, show v + (u - v) = u by ring]
  exact Subset.antisymm (hSubset h) (hSubset h.symm)

/-- An escaping outgoing branch, the connecting orbit,
and an escaping incoming branch have pairwise disjoint
images. The limiting heights bound each nondecreasing orbit. -/
theorem disjoint_escaping_and_connecting_morse_orbits
    (f : M → ℝ) (hf : Continuous f)
    (Φ : M × ℝ → M) (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hMono : ∀ y, Monotone (fun t => f (Φ (y, t))))
    {p q x y₀ y₁ : M}
    (hP : Tendsto (fun t => Φ (x, t)) atBot (𝓝 p))
    (hQ : Tendsto (fun t => Φ (x, t)) atTop (𝓝 q))
    (hLim₁ : Tendsto (fun t => Φ (y₁, t)) atTop (𝓝 q))
    (hEscape₀ : ∃ t, f q < f (Φ (y₀, t))) (hEscape₁ : ∃ t, f (Φ (y₁, t)) < f p) :
    let S (y : M) := range (fun t => Φ (y, t))
    Disjoint (S y₀) (S x) ∧ Disjoint (S y₀) (S y₁) ∧ Disjoint (S x) (S y₁) := by
  dsimp only
  obtain ⟨s₀, hs₀⟩ := hEscape₀
  obtain ⟨s₁, hs₁⟩ := hEscape₁
  have hAtBot (t : ℝ) : f p ≤ f (Φ (x, t)) :=
    (hMono x).le_of_tendsto (hf.continuousAt.tendsto.comp hP) t
  have hAtTop {y : M} (hLim : Tendsto (fun t => Φ (y, t)) atTop (𝓝 q)) (t : ℝ) :
      f (Φ (y, t)) ≤ f q :=
    (hMono y).ge_of_tendsto (hf.continuousAt.tendsto.comp hLim) t
  have hOutgoing {y : M} (hLim : Tendsto (fun t => Φ (y, t)) atTop (𝓝 q)) :
      Disjoint (range (fun t => Φ (y₀, t))) (range (fun t => Φ (y, t))) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    have hEq := orbit_range_eq_of_common_point Φ hAdd ht.symm
    obtain ⟨u, hu⟩ := hEq ▸ mem_range_self s₀
    exact hs₀.not_ge (hu ▸ hAtTop hLim u)
  refine ⟨hOutgoing hQ, hOutgoing hLim₁, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  have hEq := orbit_range_eq_of_common_point Φ hAdd ht
  obtain ⟨u, hu⟩ := hEq ▸ mem_range_self s₁
  exact hs₁.not_ge (hu ▸ hAtBot u)

end

end Uniruledness.AbelianCover
