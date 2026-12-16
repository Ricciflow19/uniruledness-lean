import Uniruledness.AbelianCover.BackwardEscapeFromMorseCriticalSheets

/-! Saturate the lower open parts of a Morse band by
the gradient flow and account for its limit basins. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {M : Type} [TopologicalSpace M]

/-- The union of flow orbits passing through the set. -/
def flowOrbitSaturation (Φ : M × ℝ → M) (A : Set M) : Set M :=
  {x | ∃ t, Φ (x, t) ∈ A}

/-- Saturating an open set by a continuous flow preserves openness. -/
theorem isOpen_flowOrbitSaturation
    (Φ : M × ℝ → M) (hΦ : Continuous Φ) {A : Set M} (hA : IsOpen A) :
    IsOpen (flowOrbitSaturation Φ A) := by
  rw [show flowOrbitSaturation Φ A = ⋃ t : ℝ, (fun x => Φ (x, t)) ⁻¹' A from by
    ext x
    simp [flowOrbitSaturation]]
  exact isOpen_iUnion fun _ => hA.preimage (hΦ.comp (continuous_id.prodMk continuous_const))

/-- Applying orbit saturation twice has the same effect as applying it once. -/
theorem flowOrbitSaturation_idem (Φ : M × ℝ → M)
    (hZero : ∀ x, Φ (x, 0) = x)
    (hAdd : ∀ x t s, Φ (x, t + s) = Φ (Φ (x, t), s)) (A : Set M) :
    flowOrbitSaturation Φ (flowOrbitSaturation Φ A) = flowOrbitSaturation Φ A := by
  ext x
  constructor
  · rintro ⟨s, t, ht⟩
    exact ⟨s + t, by rwa [hAdd]⟩
  · intro hx
    exact ⟨0, by rwa [hZero]⟩

/-- Orbits of a monotone height flow cannot visit both
parts of an open separation of a height band. -/
theorem disjoint_flowOrbitSaturation_of_open_height_split
    (f : M → ℝ) (Φ : M × ℝ → M) (hΦ : Continuous Φ)
    (hMono : ∀ x, Monotone (fun t => f (Φ (x, t))))
    {a l : ℝ} {A B : Set M} (hA : IsOpen A) (hB : IsOpen B) (hDis : Disjoint A B)
    (hCover : A ∪ B = f ⁻¹' Ioo a l) :
    Disjoint (flowOrbitSaturation Φ A) (flowOrbitSaturation Φ B) := by
  apply disjoint_left.mpr
  rintro x ⟨s, hs⟩ ⟨t, ht⟩
  let γ (w : ℝ) := Φ (x, w)
  have hγ : Continuous γ := hΦ.comp (continuous_const.prodMk continuous_id)
  have hA' : γ s ∈ f ⁻¹' Ioo a l := by rw [← hCover]; exact Or.inl hs
  have hB' : γ t ∈ f ⁻¹' Ioo a l := by rw [← hCover]; exact Or.inr ht
  have hImage : γ '' uIcc s t ⊆ A ∪ B := by
    rintro _ ⟨w, hw, rfl⟩
    have hm := (hMono x).mapsTo_uIcc hw
    rw [hCover]
    exact (ordConnected_Ioo.uIcc_subset hA' hB') hm
  have hPc : IsPreconnected (γ '' uIcc s t) := isPreconnected_uIcc.image γ hγ.continuousOn
  have hh := hPc.subset_left_of_subset_union hA hB hDis hImage
    ⟨γ s, mem_image_of_mem _ left_mem_uIcc, hs⟩
  exact disjoint_left.mp hDis (hh (mem_image_of_mem _ right_mem_uIcc)) ht

/-- A backward basin above a regular height cannot meet
the orbit saturation of a set strictly below that height. -/
theorem disjoint_backward_basin_flowOrbitSaturation_below
    (f : M → ℝ) (hf : Continuous f) (Φ : M × ℝ → M)
    (hMono : ∀ x, Monotone (fun t => f (Φ (x, t))))
    {l : ℝ} {p : M} (hp : l ≤ f p)
    {A : Set M} (hA : A ⊆ f ⁻¹' Iio l) :
    Disjoint {x | Tendsto (fun t => Φ (x, t)) atBot (𝓝 p)} (flowOrbitSaturation Φ A) := by
  apply disjoint_left.mpr
  rintro x hx ⟨t, ht⟩
  have hLim : f p ≤ f (Φ (x, t)) :=
    le_of_tendsto ((hf.tendsto p).comp hx) ((eventually_le_atBot t).mono fun _ hst => hMono x hst)
  exact (show f (Φ (x, t)) < l from hA ht).not_ge (hp.trans hLim)

variable {D : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

set_option maxHeartbeats 8700000 in
/-- An orbit in the full open band visits the lower open
band or belongs to a backward basin of an upper critical
point. -/
theorem open_height_band_subset_flowOrbitSaturation_union_backward_basins
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ y : M, TangentSpace (Model D) y)
    (Φ : M × ℝ → M) (hΦ : Continuous Φ)
    (hZero : ∀ x, Φ (x, 0) = x) (hFlow : ∀ x, IsMIntegralCurve (I := Model D) (fun t => Φ (x, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model D) R f x (W x))
    {a l b : ℝ} (hal : a < l) (hK : IsCompact (f ⁻¹' Icc l b))
    (hDistinct : InjOn f {y | mfderiv (Model D) R f y = 0})
    (hPos : ∀ y, f y ∈ Icc l b → mfderiv (Model D) R f y ≠ 0 →
      (0 : ℝ) < mfderiv (Model D) R f y (W y))
    {A B : Set M} (hCover : A ∪ B = f ⁻¹' Ioo a l) :
    let Crit := {p : M // f p ∈ Icc l b ∧ mfderiv (Model D) R f p = 0}
    f ⁻¹' Ioo a b ⊆ flowOrbitSaturation Φ A ∪ flowOrbitSaturation Φ B ∪
      ⋃ p : Crit, {x | Tendsto (fun t => Φ (x, t)) atBot (𝓝 p.val)} := by
  dsimp only
  let sat := flowOrbitSaturation Φ
  intro x hx
  change f x ∈ Ioo a b at hx
  have hLower (t : ℝ) (ht : f (Φ (x, t)) ∈ Ioo a l) : x ∈ sat A ∪ sat B := by
    rcases (hCover.symm ▸ ht : Φ (x, t) ∈ A ∪ B) with h | h
    · exact Or.inl ⟨t, h⟩
    · exact Or.inr ⟨t, h⟩
  by_cases hxl : f x < l
  · exact Or.inl (hLower 0 (by rw [hZero]; exact ⟨hx.1, hxl⟩))
  · have hInc : f ⁻¹' Icc l (f x) ⊆ f ⁻¹' Icc l b :=
      preimage_mono (Icc_subset_Icc_right hx.2.le)
    have hK' := hK.of_isClosed_subset (isClosed_Icc.preimage hf.continuous) hInc
    rcases gradient_orbit_descends_past_or_converges_to_critical_point f hf W Φ hΦ hZero hFlow hAdd
        hNonneg hK' hDistinct (fun y hy => hPos y (hInc hy)) with
      ⟨t, ht, hlt⟩ | ⟨y, hy, hCrit, hLim⟩
    · let v := (max a (f (Φ (x, t))) + l) / 2
      have hv : v ∈ Ioo a l := by
        have h := max_lt hal hlt
        dsimp [v]
        exact ⟨by linarith [le_max_left a (f (Φ (x, t)))], by linarith⟩
      have hvlo : f (Φ (x, t)) ≤ v := by
        have h := max_lt hal hlt
        dsimp [v]
        linarith [le_max_right a (f (Φ (x, t)))]
      have hvhi : v ≤ f (Φ (x, 0)) := by rw [hZero]; exact hv.2.le.trans (le_of_not_gt hxl)
      have hCont : Continuous (fun s => f (Φ (x, s))) :=
        hf.continuous.comp (hΦ.comp (continuous_const.prodMk continuous_id))
      obtain ⟨w, _, hw⟩ := intermediate_value_Icc ht hCont.continuousOn ⟨hvlo, hvhi⟩
      change f (Φ (x, w)) = v at hw
      exact Or.inl (hLower w (by rw [hw]; exact hv))
    · exact Or.inr (mem_iUnion.mpr ⟨⟨y, hInc hy, hCrit⟩, hLim⟩)

end

end Uniruledness.AbelianCover
