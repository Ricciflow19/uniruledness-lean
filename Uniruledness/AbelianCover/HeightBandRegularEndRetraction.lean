import Uniruledness.AbelianCover.RegularBandFlow

/-! Extend a closed height band through regular end collars
without changing its retraction type. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

set_option maxHeartbeats 6100000 in
/-- Flow a slightly enlarged compact band back to the
original band, fixing the original band pointwise. -/
theorem exists_height_band_retraction_of_regular_end_windows
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    {a b ε η : ℝ} (hab : a ≤ b) (hε : 0 < ε) (hεη : ε < η)
    (hK : IsCompact (f ⁻¹' Icc (a - η) (b + η)))
    (hRegNear : ∀ x, f x ∈ Icc (a - η) (a + η) ∪ Icc (b - η) (b + η) →
      mfderiv (Model D) R f x ≠ 0)
    (hSep : a + η ≤ b - η) :
    ∃ r : C(↥(f ⁻¹' Icc (a - ε) (b + ε)), ↥(f ⁻¹' Icc a b)),
      ∀ x : ↥(f ⁻¹' Icc a b),
        r ⟨x.val, ⟨by linarith [x.property.1], by linarith [x.property.2]⟩⟩ = x := by
  let C := f ⁻¹' (Icc (a - η) (a + η) ∪ Icc (b - η) (b + η))
  have hC : IsCompact C := hK.of_isClosed_subset
    ((isClosed_Icc.union isClosed_Icc).preimage hf.continuous) (by
      rintro x (hl | hu)
      · exact ⟨hl.1, by linarith [hl.2]⟩
      · exact ⟨by linarith [hu.1], hu.2⟩)
  obtain ⟨K', W, hK', hOff, hW, hUnit, _⟩ :=
    exists_compactlySupported_unitHeightVectorField_matching f hf hC isClosed_empty
      (empty_subset _) isOpen_empty (empty_subset _) hRegNear (fun _ => 0) contMDiffOn_empty (by simp)
  obtain ⟨Φ, hΦ, hZero, hFlow, _⟩ := exists_smooth_manifoldFlow_of_compact_support W hW hK' hOff
  let X := f ⁻¹' Icc (a - ε) (b + ε)
  let h (x : X) := f x.val
  let q (x : X) := max a (min b (h x))
  let P (x : X) := Φ (x.val, q x - h x)
  have hh : Continuous h := hf.continuous.comp continuous_subtype_val
  have hq : Continuous q := continuous_const.max (continuous_const.min hh)
  have hP : Continuous P := hΦ.continuous.comp (continuous_subtype_val.prodMk (hq.sub hh))
  have hbds (x : X) : h x ∈ Icc (a - ε) (b + ε) := x.property
  have hqB (x : X) : q x ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hHeight (x : X) : f (P x) = q x := by
    by_cases hLow : h x < a
    · have hqEq : q x = a := max_eq_left ((min_le_right _ _).trans hLow.le)
      have hxl : h x ∈ Ioo (a - η) (a + η) :=
        ⟨by linarith [(hbds x).1], by linarith⟩
      have hal : a ∈ Ioo (a - η) (a + η) := ⟨by linarith, by linarith⟩
      change f (Φ (x.val, q x - h x)) = q x
      rw [hqEq]
      exact regularBandFlow_height_eq f hf W Φ hΦ hZero hFlow
        (fun y hy => hUnit y (Or.inl (Ioo_subset_Icc_self hy))) x.val hxl hal rfl
    · by_cases hHigh : b < h x
      · have hqEq : q x = b := by simp only [q, min_eq_left hHigh.le, max_eq_right hab]
        have hxu : h x ∈ Ioo (b - η) (b + η) :=
          ⟨by linarith, by linarith [(hbds x).2]⟩
        have hbu : b ∈ Ioo (b - η) (b + η) := ⟨by linarith, by linarith⟩
        change f (Φ (x.val, q x - h x)) = q x
        rw [hqEq]
        exact regularBandFlow_height_eq f hf W Φ hΦ hZero hFlow
          (fun y hy => hUnit y (Or.inr (Ioo_subset_Icc_self hy))) x.val hxu hbu rfl
      · have hqEq : q x = h x :=
          by simp only [q, min_eq_right (le_of_not_gt hHigh), max_eq_right (le_of_not_gt hLow)]
        change f (Φ (x.val, q x - h x)) = q x
        rw [hqEq, sub_self, hZero]
  have hIn (x : X) : P x ∈ f ⁻¹' Icc a b := by
    change f (P x) ∈ Icc a b
    rw [hHeight]
    exact hqB x
  let r : C(X, ↥(f ⁻¹' Icc a b)) :=
    ⟨fun x => ⟨P x, hIn x⟩, hP.subtype_mk _⟩
  refine ⟨r, fun x => Subtype.ext ?_⟩
  change Φ (x.val, max a (min b (f x.val)) - f x.val) = x.val
  rw [min_eq_right x.property.2, max_eq_right x.property.1, sub_self, hZero]

end

end Uniruledness.AbelianCover
