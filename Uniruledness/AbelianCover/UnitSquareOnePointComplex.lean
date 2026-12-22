import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-! The unit square compactifies the complex plane by collapsing its
boundary to the point at infinity. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology unitInterval
open scoped OnePoint Topology.Homotopy

noncomputable section

private def squareComplex (p : I × I) : ℂ := ⟨2 * p.1.val - 1, 2 * p.2.val - 1⟩

private theorem squareComplex_continuous : Continuous squareComplex := by
  apply Continuous.congr (f := fun p : I × I => ((2 * p.1.val - 1 : ℝ) : ℂ) +
    ((2 * p.2.val - 1 : ℝ) : ℂ) * Complex.I)
  · fun_prop
  · intro p
    exact Complex.ext (by simp [squareComplex]) (by simp [squareComplex])

private def maxCoord (z : ℂ) : ℝ := max |z.re| |z.im|

private theorem maxCoord_nonneg (z : ℂ) : 0 ≤ maxCoord z :=
  (abs_nonneg _).trans (le_max_left _ _)

private theorem maxCoord_le_norm (z : ℂ) : maxCoord z ≤ ‖z‖ :=
  max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)

private theorem maxCoord_smul (a : ℝ) (ha : 0 ≤ a) (z : ℂ) : maxCoord (a • z) = a * maxCoord z := by
  simp only [maxCoord, Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg ha]
  rw [mul_max_of_nonneg _ _ ha]

private def squareRadius (p : I × I) : ℝ := maxCoord (squareComplex p)

private theorem squareRadius_continuous : Continuous squareRadius := by
  unfold squareRadius maxCoord
  exact (Complex.continuous_re.comp squareComplex_continuous).abs.max
    (Complex.continuous_im.comp squareComplex_continuous).abs

private theorem squareRadius_le_one (p : I × I) : squareRadius p ≤ 1 := by
  rcases p with ⟨s, t⟩
  change max |2 * s.val - 1| |2 * t.val - 1| ≤ 1
  apply max_le <;> rw [abs_le] <;> constructor <;>
    linarith [s.property.1, s.property.2, t.property.1, t.property.2]

private theorem squareRadius_eq_one_of_edge {p : I × I}
    (h : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) : squareRadius p = 1 := by
  apply le_antisymm (squareRadius_le_one p)
  rcases p with ⟨s, t⟩
  change 1 ≤ max |2 * s.val - 1| |2 * t.val - 1|
  change s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1 at h
  rcases h with h | h | h | h
  · subst s
    have hs : |2 * (0 : I).val - 1| = 1 := by norm_num
    rw [hs]
    exact le_max_left _ _
  · subst s
    have hs : |2 * (1 : I).val - 1| = 1 := by norm_num
    rw [hs]
    exact le_max_left _ _
  · subst t
    have ht : |2 * (0 : I).val - 1| = 1 := by norm_num
    rw [ht]
    exact le_max_right _ _
  · subst t
    have ht : |2 * (1 : I).val - 1| = 1 := by norm_num
    rw [ht]
    exact le_max_right _ _

private theorem squareRadius_edge_of_eq_one {p : I × I} (h : squareRadius p = 1) :
    p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 := by
  rcases p with ⟨s, t⟩
  change max |2 * s.val - 1| |2 * t.val - 1| = 1 at h
  rcases le_total |2 * s.val - 1| |2 * t.val - 1| with h' | h'
  · rw [max_eq_right h', abs_eq (by norm_num : 0 ≤ (1 : ℝ))] at h
    rcases h with h | h
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext (by change t.val = 1; linarith))))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext (by change t.val = 0; linarith))))
  · rw [max_eq_left h', abs_eq (by norm_num : 0 ≤ (1 : ℝ))] at h
    rcases h with h | h
    · exact Or.inr (Or.inl (Subtype.ext (by change s.val = 1; linarith)))
    · exact Or.inl (Subtype.ext (by change s.val = 0; linarith))

private def squarePlane (p : I × I) : ℂ := (1 - squareRadius p)⁻¹ • squareComplex p

private def squareCollapse (p : I × I) : OnePoint ℂ :=
  if squareRadius p < 1 then (squarePlane p : OnePoint ℂ) else ∞

private theorem squareCollapse_continuous : Continuous squareCollapse := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : squareRadius p < 1
  · have hP : ContinuousAt squarePlane p :=
      (((continuous_const.sub squareRadius_continuous).continuousAt).inv₀ (sub_ne_zero.mpr hp.ne')).smul
        squareComplex_continuous.continuousAt
    have hC : ContinuousAt (fun q => (squarePlane q : OnePoint ℂ)) p := OnePoint.continuous_coe.continuousAt.comp hP
    apply hC.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt squareRadius_continuous continuous_const).mem_nhds hp] with q hq
    exact ite_eq_left hq
  · have hr : squareRadius p = 1 := le_antisymm (squareRadius_le_one p) (le_of_not_gt hp)
    change Tendsto squareCollapse (𝓝 p) (𝓝 (squareCollapse p))
    rw [squareCollapse, ite_eq_right hp]
    apply OnePoint.le_nhds_infty.mpr
    intro K hClosed hCompact
    obtain ⟨R, hR⟩ := hCompact.isBounded.subset_closedBall (0 : ℂ)
    let M := max 0 R
    have hM : 0 ≤ M := le_max_left _ _
    have hDen : 0 < 1 + M := by linarith
    have hNear : M / (1 + M) < squareRadius p := by rw [hr, div_lt_one hDen]; linarith
    change ∀ᶠ q in 𝓝 p, squareCollapse q ∈ (↑) '' Kᶜ ∪ {∞}
    filter_upwards [(isOpen_lt continuous_const squareRadius_continuous).mem_nhds hNear] with q hq
    change M / (1 + M) < squareRadius q at hq
    by_cases hq' : squareRadius q < 1
    · rw [squareCollapse, ite_eq_left hq']
      left
      refine ⟨squarePlane q, ?_, rfl⟩
      intro hmem
      have hUpper : ‖squarePlane q‖ ≤ R := by simpa using hR hmem
      have hLower : M < ‖squarePlane q‖ := by
        have hSub : 0 < 1 - squareRadius q := sub_pos.mpr hq'
        have hRatio : M < squareRadius q / (1 - squareRadius q) := by
          have hh : M < squareRadius q * (1 + M) := (div_lt_iff₀ hDen).mp hq
          exact (lt_div_iff₀ hSub).mpr (by nlinarith only [hh])
        have hD := maxCoord_le_norm (squareComplex q)
        rw [squarePlane, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hSub.le)]
        rw [div_eq_inv_mul] at hRatio
        exact hRatio.trans_le (mul_le_mul_of_nonneg_left hD (inv_nonneg.mpr hSub.le))
      exact (not_lt_of_ge (hUpper.trans (le_max_right 0 R))) hLower
    · exact Or.inr (mem_singleton_iff.mpr (ite_eq_right hq'))

/-- A square with its boundary collapsed, viewed as the one-point
compactification of the complex line. -/
def unitSquareOnePointComplex : C(I × I, OnePoint ℂ) := ⟨squareCollapse, squareCollapse_continuous⟩

/-- Exactly the square boundary maps to infinity. -/
theorem unitSquareOnePointComplex_eq_infty_iff (p : I × I) : unitSquareOnePointComplex p = ∞ ↔
    p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 := by
  change squareCollapse p = ∞ ↔ _
  unfold squareCollapse
  split_ifs with h
  · refine iff_of_false (OnePoint.coe_ne_infty _) ?_
    intro he
    exact h.ne (squareRadius_eq_one_of_edge he)
  · exact ⟨fun _ => squareRadius_edge_of_eq_one (le_antisymm (squareRadius_le_one p) (le_of_not_gt h)), fun _ => rfl⟩

/-- Away from the collapsed boundary the square map is injective. -/
theorem unitSquareOnePointComplex_eq_of_ne_infty {p q : I × I}
    (h : unitSquareOnePointComplex p = unitSquareOnePointComplex q)
    (hp : unitSquareOnePointComplex p ≠ ∞) : p = q := by
  have hp' : squareRadius p < 1 := by
    by_contra hh
    exact hp (ite_eq_right hh)
  have hq' : squareRadius q < 1 := by
    by_contra hh
    exact hp (h.trans (ite_eq_right hh))
  have hEq : squarePlane p = squarePlane q := OnePoint.coe_injective (by
    change squareCollapse p = squareCollapse q at h
    simpa only [squareCollapse, ite_eq_left hp', ite_eq_left hq'] using h)
  have hDen₁ : 0 < 1 - squareRadius p := sub_pos.mpr hp'
  have hDen₂ : 0 < 1 - squareRadius q := sub_pos.mpr hq'
  have hMax := congrArg maxCoord hEq
  change maxCoord ((1 - squareRadius p)⁻¹ • squareComplex p) =
    maxCoord ((1 - squareRadius q)⁻¹ • squareComplex q) at hMax
  rw [maxCoord_smul _ (inv_nonneg.mpr hDen₁.le), maxCoord_smul _ (inv_nonneg.mpr hDen₂.le)] at hMax
  change (1 - squareRadius p)⁻¹ * squareRadius p = (1 - squareRadius q)⁻¹ * squareRadius q at hMax
  rw [← div_eq_inv_mul, ← div_eq_inv_mul, div_eq_div_iff hDen₁.ne' hDen₂.ne'] at hMax
  have hR : squareRadius p = squareRadius q := by nlinarith only [hMax]
  change (1 - squareRadius p)⁻¹ • squareComplex p = (1 - squareRadius q)⁻¹ • squareComplex q at hEq
  rw [← hR] at hEq
  have hC := congrArg (fun v : ℂ => (1 - squareRadius p) • v) hEq
  simp only [smul_smul, mul_inv_cancel₀ hDen₁.ne', one_smul] at hC
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · have hRe := congrArg Complex.re hC
    change 2 * p.1.val - 1 = 2 * q.1.val - 1 at hRe
    linarith
  · have hIm := congrArg Complex.im hC
    change 2 * p.2.val - 1 = 2 * q.2.val - 1 at hIm
    linarith

/-- The square collapse is onto the compactified complex plane. -/
theorem unitSquareOnePointComplex_surjective : Surjective unitSquareOnePointComplex := by
  intro z
  induction z using OnePoint.rec with
  | infty => exact ⟨(0, 0), (unitSquareOnePointComplex_eq_infty_iff _).mpr (Or.inl rfl)⟩
  | coe z =>
    let R := maxCoord z
    have hR : 0 ≤ R := maxCoord_nonneg z
    have hDen : 0 < 1 + R := by linarith
    let w := (1 + R)⁻¹ • z
    have hW : maxCoord w = R / (1 + R) := by
      rw [maxCoord_smul _ (inv_nonneg.mpr hDen.le), div_eq_inv_mul]
    have hLt : maxCoord w < 1 := by rw [hW, div_lt_one hDen]; linarith
    have hRe : -1 ≤ w.re ∧ w.re ≤ 1 := abs_le.mp ((le_max_left _ _).trans hLt.le)
    have hIm : -1 ≤ w.im ∧ w.im ≤ 1 := abs_le.mp ((le_max_right _ _).trans hLt.le)
    let p : I × I := (⟨(w.re + 1) / 2, ⟨by linarith [hRe.1], by linarith [hRe.2]⟩⟩,
      ⟨(w.im + 1) / 2, ⟨by linarith [hIm.1], by linarith [hIm.2]⟩⟩)
    have hP : squareComplex p = w := by
      apply Complex.ext <;> change 2 * ((_ + 1) / 2) - 1 = _ <;> ring
    have hPr : squareRadius p = maxCoord w := congrArg maxCoord hP
    refine ⟨p, ?_⟩
    change squareCollapse p = _
    rw [squareCollapse, ite_eq_left (hPr.trans_lt hLt)]
    apply congrArg ((↑) : ℂ → OnePoint ℂ)
    rw [squarePlane, hP, hPr, hW]
    change (1 - R / (1 + R))⁻¹ • ((1 + R)⁻¹ • z) = z
    have hRec : 1 - R / (1 + R) = (1 + R)⁻¹ := by field_simp; ring
    rw [hRec, inv_inv, smul_smul, mul_inv_cancel₀ hDen.ne', one_smul]

/-- The closed unit complex disc is contained in the central
three quarters of the second coordinate of the compactifying square. -/
theorem unitSquareOnePointComplex_second_le_threeQuarters
    (p : I × I) (z : ℂ) (h : unitSquareOnePointComplex p = (z : OnePoint ℂ))
    (hz : ‖z‖ ≤ 1) : p.2.val ≤ 3 / 4 := by
  have hr : squareRadius p < 1 := by
    by_contra hh
    exact (OnePoint.coe_ne_infty z) (h.symm.trans (ite_eq_right hh))
  have hEq : squarePlane p = z := OnePoint.coe_injective (by
    change squareCollapse p = (z : OnePoint ℂ) at h
    simpa only [squareCollapse, ite_eq_left hr] using h)
  have hMax : maxCoord (squarePlane p) ≤ 1 := hEq.symm ▸ ((maxCoord_le_norm z).trans hz)
  change maxCoord ((1 - squareRadius p)⁻¹ • squareComplex p) ≤ 1 at hMax
  have hDen : 0 < 1 - squareRadius p := sub_pos.mpr hr
  rw [maxCoord_smul _ (inv_nonneg.mpr hDen.le)] at hMax
  change (1 - squareRadius p)⁻¹ * squareRadius p ≤ 1 at hMax
  rw [← div_eq_inv_mul, div_le_one hDen] at hMax
  have hR : squareRadius p ≤ 1 / 2 := by linarith
  have ht : |2 * p.2.val - 1| ≤ squareRadius p := le_max_right _ _
  have h' := (abs_le.mp (ht.trans hR)).2
  linarith

/-- The continuous square collapse is a quotient map. -/
theorem unitSquareOnePointComplex_isQuotientMap : IsQuotientMap unitSquareOnePointComplex :=
  unitSquareOnePointComplex.continuous.isClosedMap.isQuotientMap unitSquareOnePointComplex.continuous
    unitSquareOnePointComplex_surjective

end

end Uniruledness.AbelianCover
