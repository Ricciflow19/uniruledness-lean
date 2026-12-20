import Uniruledness.AbelianCover.SmoothMonotoneHeightReplacement
import Uniruledness.AbelianCover.VariableWidthMorseTubeCancellation

/-! A decreasing replacement near one height uses only the
transverse width required to reach that height, plus strict slack. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private theorem exists_decreasing_height_replacement_between_end_values
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {l u : ℝ} (hlu : l < u)
    (hOrder : h u < h l) (hL : deriv h l < 0) (hU : deriv h u < 0)
    {lo hi : ℝ} (hRange : ∀ t ∈ Icc l u, h t ∈ Icc lo hi) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ t ∉ Icc l u, β t = 0) ∧
      ∀ t ∈ Icc l u, h t + β t ∈ Icc (h u) (h l) ∧ deriv h t + deriv β t < 0 := by
  have hNeg : ContDiff ℝ ∞ (fun t => -h t) := hh.neg
  have hNegDer (t : ℝ) : deriv (fun t => -h t) t = -deriv h t :=
    ((hh.differentiable (by simp) t).hasDerivAt.neg).deriv
  obtain ⟨α, hα, hαSupp, hαDer⟩ := exists_smooth_monotone_height_replacement hNeg hlu
    (neg_lt_neg hOrder) (hNegDer l ▸ neg_pos.mpr hL) (hNegDer u ▸ neg_pos.mpr hU)
    (lo := -hi) (hi := -lo) (fun t ht => ⟨neg_le_neg (hRange t ht).2, neg_le_neg (hRange t ht).1⟩)
  let β (t : ℝ) := -α t
  let g := h + β
  have hβ : ContDiff ℝ ∞ β := hα.neg
  have hSupport (t : ℝ) (ht : t ∉ Icc l u) : β t = 0 := by simp [β, hαSupp t ht]
  have hDer (t : ℝ) (ht : t ∈ Icc l u) : deriv h t + deriv β t < 0 := by
    have hPos := (hαDer t ht).2
    rw [hNegDer] at hPos
    have hβDer : deriv β t = -deriv α t := ((hα.differentiable (by simp) t).hasDerivAt.neg).deriv
    rw [hβDer]
    linarith
  have hg : ContDiff ℝ ∞ g := hh.add hβ
  have hAnti : AntitoneOn g (Icc l u) := by
    refine (strictAntiOn_of_deriv_neg (convex_Icc _ _) hg.continuous.continuousOn ?_).antitoneOn
    intro t ht
    rw [show deriv g t = deriv h t + deriv β t from
      deriv_add (hh.differentiable (by simp) t) (hβ.differentiable (by simp) t)]
    exact hDer t (interior_subset ht)
  have hβL : β l = 0 := by
    have he : β =ᶠ[𝓝[<] l] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hSupport t (fun h => ht.not_ge h.1)
    exact tendsto_nhds_unique hβ.continuous.continuousWithinAt (tendsto_const_nhds.congr' he.symm)
  have hβU : β u = 0 := by
    have he : β =ᶠ[𝓝[>] u] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hSupport t (fun h => ht.not_ge h.2)
    exact tendsto_nhds_unique hβ.continuous.continuousWithinAt (tendsto_const_nhds.congr' he.symm)
  have hGL : g l = h l := by change h l + β l = h l; rw [hβL, add_zero]
  have hGU : g u = h u := by change h u + β u = h u; rw [hβU, add_zero]
  refine ⟨β, hβ, hSupport, fun t ht => ⟨?_, hDer t ht⟩⟩
  change g t ∈ Icc (h u) (h l)
  rw [← hGU, ← hGL]
  exact ⟨hAnti ht ⟨hlu.le, le_rfl⟩ ht.2, hAnti ⟨le_rfl, hlu.le⟩ ht ht.1⟩

private theorem exists_smooth_positive_width {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ ∀ x,
      max x 0 + ε / 2 ≤ a x ∧ a x ≤ max x 0 + ε := by
  let a (x : ℝ) := ε / 2 + (x + Real.sqrt (x ^ 2 + (ε / 2) ^ 2)) / 2
  have hRoot (x : ℝ) : 0 < x ^ 2 + (ε / 2) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (half_pos hε))
  have hSqrt : ContDiff ℝ ∞ (fun x : ℝ => Real.sqrt (x ^ 2 + (ε / 2) ^ 2)) :=
    (contDiff_id.pow 2 |>.add contDiff_const).sqrt (fun x => (hRoot x).ne')
  refine ⟨a, contDiff_const.add ((contDiff_id.add hSqrt).div_const _), fun x => ?_⟩
  have hLX : |x| ≤ Real.sqrt (x ^ 2 + (ε / 2) ^ 2) := by
    rw [Real.le_sqrt (abs_nonneg _) (hRoot x).le, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hUX : Real.sqrt (x ^ 2 + (ε / 2) ^ 2) ≤ |x| + ε / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨add_nonneg (abs_nonneg _) (half_pos hε).le, ?_⟩
    nlinarith [sq_abs x, mul_nonneg (abs_nonneg x) (half_pos hε).le]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, abs_of_nonneg hx] at *
    dsimp [a]
    exact ⟨by linarith, by linarith⟩
  · rw [max_eq_right hx, abs_of_nonpos hx] at *
    dsimp [a]
    exact ⟨by linarith, by linarith⟩

variable {E V D M : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev J (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev R := J ℝ

set_option maxHeartbeats 9400000 in
/-- Pointwise transverse widths on either side of one intermediate height
allow cancellation inside a prescribed height window. A long tube may
have small width near the chosen height independently of its oscillation. -/
theorem exists_cancel_separable_morse_tube_with_height_dependent_widths_in_band
    (f : M → ℝ) (hf : ContMDiff (J D) R ∞ f) (p q : M)
    (T : OpenPartialHomeomorph (ℝ × (E × V)) M)
    (hT : ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ T T.source)
    (hTi : ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ T.symm T.target)
    {l u lo hi a b m ε : ℝ} (hlu : l < u) (hε : 0 < ε)
    (hml : lo ≤ m) (hmu : m ≤ hi) (hLo : a < lo - ε) (hHi : hi + ε < b)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (hOrder : h u < h l) (hL : deriv h l < 0) (hU : deriv h u < 0)
    (hEndL : h l ≤ m + ε / 4) (hEndU : m - ε / 4 ≤ h u)
    (hRange : ∀ t ∈ Icc l u, h t ∈ Icc lo hi)
    (hProfile : ∀ z ∈ T.source, f (T z) = h z.1 + quadraticMorseFunction z.2)
    (hDomain : ∀ t ∈ Icc l u, {t} ×ˢ
      (closedBall (0 : E) (Real.sqrt (max (h t - m) 0 + ε)) ×ˢ
        closedBall (0 : V) (Real.sqrt (max (m - h t) 0 + ε))) ⊆ T.source)
    (pAxis qAxis : ℝ) (hpAxis : pAxis ∈ Icc l u) (hqAxis : qAxis ∈ Icc l u)
    (hp : T (pAxis, 0) = p) (hq : T (qAxis, 0) = q)
    (hCrit : ∀ x ∈ T.target, f x ∈ Ioo a b → mfderiv (J D) R f x = 0 → x ∈ ({p, q} : Set M)) :
    ∃ g : M → ℝ, ContMDiff (J D) R ∞ g ∧
      (∃ K ⊆ T.target, IsCompact K ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo a b) ∧ MapsTo g K (Ioo a b)) ∧
      {x | mfderiv (J D) R g x = 0} = {x | mfderiv (J D) R f x = 0} \ {p, q} := by
  obtain ⟨β, hβ, hSupp, hDecreasing⟩ :=
    exists_decreasing_height_replacement_between_end_values hh hlu hOrder hL hU hRange
  obtain ⟨w, hw, hWidth⟩ := exists_smooth_positive_width hε
  let A (t : ℝ) := w (h t - m)
  let B (t : ℝ) := w (m - h t)
  let α (t : ℝ) := (A t)⁻¹
  let γ (t : ℝ) := (B t)⁻¹
  have hA₀ (t : ℝ) : 0 < A t := (by have := le_max_right (h t - m) 0; linarith : 0 < max (h t - m) 0 + ε / 2).trans_le
    (hWidth (h t - m)).1
  have hB₀ (t : ℝ) : 0 < B t := (by have := le_max_right (m - h t) 0; linarith : 0 < max (m - h t) 0 + ε / 2).trans_le
    (hWidth (m - h t)).1
  have hα : ContDiff ℝ ∞ α := (hw.comp (hh.sub contDiff_const)).inv (fun t => (hA₀ t).ne')
  have hγ : ContDiff ℝ ∞ γ := (hw.comp (contDiff_const.sub hh)).inv (fun t => (hB₀ t).ne')
  let ρ := ε / (4 * (hi - lo + ε))
  have hRange₀ : lo ≤ hi := hml.trans hmu
  have hR₀ : 0 < hi - lo + ε := by linarith
  have hρ : 0 < ρ := div_pos hε (mul_pos (by norm_num) hR₀)
  have hScale : ρ * (hi - lo + ε) = ε / 4 := by dsimp [ρ]; field_simp [hR₀.ne']
  let C := 1 + ρ
  have hC : 1 < C := by dsimp [C]; linarith
  have hEstimate {x y : ℝ} (hx : x ≤ hi - lo) (hy : y ≤ max x 0 + ε / 4) : y * C < w x := by
    have hy' : y < hi - lo + ε := by
      have := max_le hx (sub_nonneg.mpr hRange₀)
      linarith
    have hWeighted : ρ * y < ε / 4 := (mul_lt_mul_of_pos_left hy' hρ).trans_eq hScale
    change y * (1 + ρ) < w x
    nlinarith [(hWidth x).1]
  have hSmall (t : ℝ) (ht : t ∈ Icc l u) : -β t * C * α t < 1 ∧ β t * C * γ t < 1 ∧
      deriv h t + deriv β t ≠ 0 := by
    have htH := hRange t ht
    have htG := (hDecreasing t ht).1
    have hLow : -β t ≤ max (h t - m) 0 + ε / 4 := by
      linarith [htG.1, le_max_left (h t - m) 0]
    have hHigh : β t ≤ max (m - h t) 0 + ε / 4 := by
      linarith [htG.2, le_max_left (m - h t) 0]
    refine ⟨?_, ?_, (hDecreasing t ht).2.ne⟩
    · change -β t * C * (A t)⁻¹ < 1
      rw [← div_eq_mul_inv, div_lt_iff₀ (hA₀ t), one_mul]
      exact hEstimate (by linarith [htH.2]) hLow
    · change β t * C * (B t)⁻¹ < 1
      rw [← div_eq_mul_inv, div_lt_iff₀ (hB₀ t), one_mul]
      exact hEstimate (by linarith [htH.1]) hHigh
  let S := {z : ℝ × (E × V) | z.1 ∈ Icc l u ∧ scaledMorseTransverseRadiusSq (α z.1) (γ z.1) z.2 ≤ 1}
  have hSub : S ⊆ T.source := by
    rintro ⟨t, x, y⟩ ⟨ht, hz⟩
    change α t * ‖x‖ ^ 2 + γ t * ‖y‖ ^ 2 ≤ 1 at hz
    have hX : ‖x‖ ^ 2 ≤ A t := by
      have hX := le_trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (hB₀ t).le) (sq_nonneg ‖y‖))) hz
      change (A t)⁻¹ * ‖x‖ ^ 2 ≤ 1 at hX
      rwa [mul_comm, ← div_eq_mul_inv, div_le_iff₀ (hA₀ t), one_mul] at hX
    have hY : ‖y‖ ^ 2 ≤ B t := by
      have hY := le_trans (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr (hA₀ t).le) (sq_nonneg ‖x‖))) hz
      change (B t)⁻¹ * ‖y‖ ^ 2 ≤ 1 at hY
      rwa [mul_comm, ← div_eq_mul_inv, div_le_iff₀ (hB₀ t), one_mul] at hY
    exact hDomain t ht ⟨mem_singleton _, mem_closedBall_zero_iff.mpr
      (Real.le_sqrt_of_sq_le (hX.trans (hWidth _).2)), mem_closedBall_zero_iff.mpr
      (Real.le_sqrt_of_sq_le (hY.trans (hWidth _).2))⟩
  obtain ⟨g, hg, hK, hOff, hBounds, hRemoved⟩ :=
    exists_cancel_variable_width_separable_morse_tube f hf T hT hTi hlu.le hC α γ h β hα hγ hh hβ
      (fun t _ => inv_pos.mpr (hA₀ t)) (fun t _ => inv_pos.mpr (hB₀ t))
      hProfile hSupp hSmall hSub
  let K := T '' S
  have hKT : K ⊆ T.target := fun _ ⟨z, hz, he⟩ => he ▸ T.map_source (hSub hz)
  have hWin (t : ℝ) (ht : t ∈ Icc l u) :
      Icc (h t - (α t)⁻¹) (h t + (γ t)⁻¹) ⊆ Ioo a b := by
    rw [show (α t)⁻¹ = A t from inv_inv _, show (γ t)⁻¹ = B t from inv_inv _]
    have htH := hRange t ht
    have hA := (hWidth (h t - m)).2
    have hB := (hWidth (m - h t)).2
    have hA' : A t ≤ h t - lo + ε :=
      hA.trans (by linarith [max_le (sub_le_sub_left hml (h t)) (sub_nonneg.mpr htH.1)])
    have hB' : B t ≤ hi - h t + ε :=
      hB.trans (by linarith [max_le (sub_le_sub_right hmu (h t)) (sub_nonneg.mpr htH.2)])
    exact Icc_subset_Ioo (by linarith) (by linarith)
  have hImage (x : M) (hx : x ∈ K) : f x ∈ Ioo a b ∧ g x ∈ Ioo a b := by
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨hWin z.1 hz.1 (hBounds z hz).1, hWin z.1 hz.1 (hBounds z hz).2⟩
  have hpK : p ∈ K := ⟨(pAxis, 0), ⟨hpAxis, by simp [scaledMorseTransverseRadiusSq]⟩, hp⟩
  have hqK : q ∈ K := ⟨(qAxis, 0), ⟨hqAxis, by simp [scaledMorseTransverseRadiusSq]⟩, hq⟩
  refine ⟨g, hg, ⟨K, hKT, hK, hOff, fun x hx => (hImage x hx).1, fun x hx => (hImage x hx).2⟩,
    hRemoved.trans ?_⟩
  ext x
  change (mfderiv (J D) R f x = 0 ∧ x ∉ K) ↔ (mfderiv (J D) R f x = 0 ∧ x ∉ ({p, q} : Set M))
  constructor
  · rintro ⟨hx, hxK⟩
    exact ⟨hx, fun he => (mem_insert_iff.mp he).elim (fun h => hxK (h.symm ▸ hpK))
      (fun h => hxK ((mem_singleton_iff.mp h).symm ▸ hqK))⟩
  · rintro ⟨hx, hxPQ⟩
    exact ⟨hx, fun hxK => hxPQ (hCrit x (hKT hxK) (hImage x hxK).1 hx)⟩

/-- Version with the two critical points specified on the entire chart. -/
theorem exists_cancel_separable_morse_tube_with_height_dependent_widths
    (f : M → ℝ) (hf : ContMDiff (J D) R ∞ f) (p q : M)
    (T : OpenPartialHomeomorph (ℝ × (E × V)) M)
    (hT : ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ T T.source)
    (hTi : ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ T.symm T.target)
    {l u lo hi a b m ε : ℝ} (hlu : l < u) (hε : 0 < ε)
    (hml : lo ≤ m) (hmu : m ≤ hi) (hLo : a < lo - ε) (hHi : hi + ε < b)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (hOrder : h u < h l) (hL : deriv h l < 0) (hU : deriv h u < 0)
    (hEndL : h l ≤ m + ε / 4) (hEndU : m - ε / 4 ≤ h u)
    (hRange : ∀ t ∈ Icc l u, h t ∈ Icc lo hi)
    (hProfile : ∀ z ∈ T.source, f (T z) = h z.1 + quadraticMorseFunction z.2)
    (hDomain : ∀ t ∈ Icc l u, {t} ×ˢ
      (closedBall (0 : E) (Real.sqrt (max (h t - m) 0 + ε)) ×ˢ
        closedBall (0 : V) (Real.sqrt (max (m - h t) 0 + ε))) ⊆ T.source)
    (pAxis qAxis : ℝ) (hpAxis : pAxis ∈ Icc l u) (hqAxis : qAxis ∈ Icc l u)
    (hp : T (pAxis, 0) = p) (hq : T (qAxis, 0) = q)
    (hCrit : {x ∈ T.target | mfderiv (J D) R f x = 0} = {p, q}) :
    ∃ g : M → ℝ, ContMDiff (J D) R ∞ g ∧
      (∃ K ⊆ T.target, IsCompact K ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo a b) ∧ MapsTo g K (Ioo a b)) ∧
      {x | mfderiv (J D) R g x = 0} = {x | mfderiv (J D) R f x = 0} \ {p, q} := by
  exact exists_cancel_separable_morse_tube_with_height_dependent_widths_in_band
    f hf p q T hT hTi hlu hε hml hmu hLo hHi h hh hOrder hL hU hEndL hEndU hRange hProfile
    hDomain pAxis qAxis hpAxis hqAxis hp hq
    (fun x hx _ hd => hCrit ▸ (show x ∈ {y ∈ T.target | mfderiv (J D) R f y = 0} from ⟨hx, hd⟩))

end

end Uniruledness.AbelianCover
