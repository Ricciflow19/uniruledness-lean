import Uniruledness.AbelianCover.RegularBandFlow
import Mathlib.Topology.Homotopy.Basic

/-! Extend a closed height band through regular end collars
without changing its retraction type. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {D M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

set_option maxHeartbeats 6800000 in
/-- A regular-ended band is a deformation retract of
its enlargement, by moving points along the end flow. -/
theorem exists_height_band_homotopyEquiv_of_regular_end_windows
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    {a b ε η : ℝ} (hab : a ≤ b) (hε : 0 < ε) (hεη : ε < η)
    (hK : IsCompact (f ⁻¹' Icc (a - η) (b + η)))
    (hRegNear : ∀ x, f x ∈ Icc (a - η) (a + η) ∪ Icc (b - η) (b + η) →
      mfderiv (Model D) R f x ≠ 0)
    (hSep : a + η ≤ b - η) :
    ∃ H : ContinuousMap.HomotopyEquiv
        ↥(f ⁻¹' Icc (a - ε) (b + ε)) ↥(f ⁻¹' Icc a b),
      (∀ x, (H.invFun x).val = x.val) ∧ H.toFun.comp H.invFun = ContinuousMap.id _ := by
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
  let qₜ (z : I × X) := h z.2 + z.1.val * (q z.2 - h z.2)
  let P (z : I × X) := Φ (z.2.val, qₜ z - h z.2)
  have hh : Continuous h := hf.continuous.comp continuous_subtype_val
  have hq : Continuous q := continuous_const.max (continuous_const.min hh)
  have hqₜ : Continuous qₜ := (hh.comp continuous_snd).add
    ((continuous_subtype_val.comp continuous_fst).mul ((hq.sub hh).comp continuous_snd))
  have hP : Continuous P := hΦ.continuous.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk (hqₜ.sub (hh.comp continuous_snd)))
  have hbds (x : X) : h x ∈ Icc (a - ε) (b + ε) := x.property
  have hqB (x : X) : q x ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hBetween {z : I × X} {l u : ℝ} (hh' : h z.2 ∈ Icc l u) (hq' : q z.2 ∈ Icc l u) :
      qₜ z ∈ Icc l u := by
    dsimp [qₜ]
    constructor
    · nlinarith [mul_nonneg z.1.property.1 (sub_nonneg.mpr hq'.1),
        mul_nonneg (sub_nonneg.mpr z.1.property.2) (sub_nonneg.mpr hh'.1)]
    · nlinarith [mul_nonneg z.1.property.1 (sub_nonneg.mpr hq'.2),
        mul_nonneg (sub_nonneg.mpr z.1.property.2) (sub_nonneg.mpr hh'.2)]
  have hHeight (z : I × X) : f (P z) = qₜ z := by
    change f (Φ (z.2.val, qₜ z - h z.2)) = qₜ z
    by_cases hLow : h z.2 < a
    · have hqEq : q z.2 = a := max_eq_left ((min_le_right _ _).trans hLow.le)
      have hx : h z.2 ∈ Icc (a - ε) a := ⟨(hbds z.2).1, hLow.le⟩
      have hy : qₜ z ∈ Icc (a - ε) a := hBetween hx (hqEq.symm ▸ ⟨by linarith, le_rfl⟩)
      exact regularBandFlow_height_eq f hf W Φ hΦ hZero hFlow
        (fun y hy' => hUnit y (Or.inl (Ioo_subset_Icc_self hy'))) z.2.val
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [hy.1], by linarith [hy.2]⟩ rfl
    · by_cases hHigh : b < h z.2
      · have hqEq : q z.2 = b := by simp only [q, min_eq_left hHigh.le, max_eq_right hab]
        have hx : h z.2 ∈ Icc b (b + ε) := ⟨hHigh.le, (hbds z.2).2⟩
        have hy : qₜ z ∈ Icc b (b + ε) := hBetween hx (hqEq.symm ▸ ⟨le_rfl, by linarith⟩)
        exact regularBandFlow_height_eq f hf W Φ hΦ hZero hFlow
          (fun y hy' => hUnit y (Or.inr (Ioo_subset_Icc_self hy'))) z.2.val
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
          ⟨by linarith [hy.1], by linarith [hy.2]⟩ rfl
      · have hqEq : q z.2 = h z.2 :=
          by simp only [q, min_eq_right (le_of_not_gt hHigh), max_eq_right (le_of_not_gt hLow)]
        have hTime : qₜ z = h z.2 := by simp [qₜ, hqEq]
        rw [hTime, sub_self, hZero]
  have hWide (z : I × X) : P z ∈ X := by
    change f (P z) ∈ Icc (a - ε) (b + ε)
    rw [hHeight]
    exact hBetween (hbds z.2) ⟨by linarith [(hqB z.2).1], by linarith [(hqB z.2).2]⟩
  have hEnd (x : X) : P (1, x) ∈ f ⁻¹' Icc a b := by
    change f (P (1, x)) ∈ Icc a b
    rw [hHeight, show qₜ (1, x) = q x by change h x + 1 * (q x - h x) = q x; ring]
    exact hqB x
  let r : C(X, ↥(f ⁻¹' Icc a b)) :=
    ⟨fun x => ⟨P (1, x), hEnd x⟩, (hP.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let j : C(↥(f ⁻¹' Icc a b), X) :=
    ⟨fun x => ⟨x.val, ⟨by linarith [x.property.1], by linarith [x.property.2]⟩⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hFix : r.comp j = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    change Φ (x.val, (h (j x) + 1 * (q (j x) - h (j x))) - h (j x)) = x.val
    have hqEq : q (j x) = h (j x) := by
      change max a (min b (f x.val)) = f x.val
      rw [min_eq_right x.property.2, max_eq_right x.property.1]
    rw [hqEq, sub_self, mul_zero, add_zero, sub_self, hZero]
  let H : (ContinuousMap.id X).Homotopy (j.comp r) :=
    ⟨⟨fun z => ⟨P z, hWide z⟩, hP.subtype_mk _⟩, fun x => Subtype.ext (by
      change Φ (x.val, (h x + 0 * (q x - h x)) - h x) = x.val
      rw [zero_mul, add_zero, sub_self, hZero]), fun _ => rfl⟩
  exact ⟨⟨r, j, ⟨H.symm⟩, hFix.symm ▸ ContinuousMap.Homotopic.refl _⟩, fun _ => rfl, hFix⟩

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
  obtain ⟨H, hH, hFix⟩ := exists_height_band_homotopyEquiv_of_regular_end_windows
    f hf hab hε hεη hK hRegNear hSep
  refine ⟨H.toFun, fun x => ?_⟩
  have he : H.invFun x = ⟨x.val, by
      exact ⟨by linarith [x.property.1], by linarith [x.property.2]⟩⟩ := Subtype.ext (hH x)
  rw [← he]
  exact congrArg (fun g : C(↥(f ⁻¹' Icc a b), ↥(f ⁻¹' Icc a b)) => g x) hFix

end

end Uniruledness.AbelianCover
