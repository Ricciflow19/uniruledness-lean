import Uniruledness.AbelianCover.QuantitativeMorseTubeCancellation
import Uniruledness.AbelianCover.MorseBirthLongitudinalProfile
import Uniruledness.AbelianCover.CompactSeparableMorseTube
import Uniruledness.AbelianCover.ManifoldModelCoordinateDerivatives
import Uniruledness.AbelianCover.BirthAttachingSphereNullhomotopy

/-! A regular separable height chart admits a compactly
supported cubic birth with any prescribed transverse signature. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

private theorem exists_quantitative_radial_plateau :
    ∃ C > (0 : ℝ), ∀ r > (0 : ℝ), ∃ χ : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧ (∀ s, χ s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s ≤ r / 2, χ s = 1) ∧ (∀ s ≥ r, χ s = 0) ∧
      ∀ s, |deriv χ s| ≤ C / r := by
  obtain ⟨L, τ, hL, hτ, hRange, hZero, hOne, hDer⟩ :=
    exists_slow_smooth_transition (η := 1) zero_lt_one
  refine ⟨2 * L, by positivity, fun r hr => ?_⟩
  let k := 2 * L / r
  let χ (s : ℝ) := 1 - τ (k * (s - r / 2))
  have hk : 0 < k := div_pos (by positivity) hr
  have hkr : k * (r / 2) = L := by dsimp [k]; field_simp
  have hχ : ContDiff ℝ ∞ χ :=
    contDiff_const.sub (hτ.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  refine ⟨χ, hχ, fun s => ⟨sub_nonneg.mpr (hRange _).2, sub_le_self _ (hRange _).1⟩, ?_, ?_, ?_⟩
  · intro s hs
    change 1 - τ (k * (s - r / 2)) = 1
    rw [hZero _ (mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr hs)), sub_zero]
  · intro s hs
    have he : L ≤ k * (s - r / 2) := hkr.symm.le.trans
      (mul_le_mul_of_nonneg_left (show r / 2 ≤ s - r / 2 by linarith) hk.le)
    change 1 - τ (k * (s - r / 2)) = 0
    rw [hOne _ he, sub_self]
  · intro s
    have hi : HasDerivAt (fun t : ℝ => k * (t - r / 2)) k s := by
      simpa using ((hasDerivAt_id s).sub_const (r / 2)).const_mul k
    have he : deriv χ s = -(deriv τ (k * (s - r / 2)) * k) :=
      (((hτ.differentiable (by simp) _).hasDerivAt.comp s hi).const_sub 1).deriv
    rw [he, abs_neg, abs_mul, abs_of_pos hk]
    exact mul_le_of_le_one_left hk.le (hDer _).1

variable {D M E V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev R := J ℝ
private abbrev P (E V : Type) := ℝ × (E × V)

set_option maxHeartbeats 8300000 in
/-- Insert a cubic pair inside a regular height chart. Its
two critical points lie on the chart axis, and both the old
and new heights of the compact support lie in the given
open height window. -/
theorem exists_birth_with_null_attaching_sphere_in_separable_regular_height_chart
    (f : M → ℝ) (hf : ContMDiff (J D) R ∞ f)
    (T : OpenPartialHomeomorph (P E V) M)
    (hT : ContMDiffOn (J (P E V)) (J D) ∞ T T.source)
    (hTi : ContMDiffOn (J D) (J (P E V)) ∞ T.symm T.target)
    (h₀ : (0 : P E V) ∈ T.source)
    {a b c : ℝ} (hc : c ∈ Ioo a b)
    (hProfile : ∀ z ∈ T.source, f (T z) = c + z.1 + quadraticMorseFunction z.2) :
    ∃ (g : M → ℝ) (K : Set M) (τ : ℝ), 0 < τ ∧ ContMDiff (J D) R ∞ g ∧
      IsCompact K ∧ K ⊆ T.target ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo a b) ∧ MapsTo g K (Ioo a b) ∧
      (Real.sqrt τ, (0 : E × V)) ∈ T.source ∧ (-Real.sqrt τ, (0 : E × V)) ∈ T.source ∧
      T (Real.sqrt τ, 0) ∈ K ∧ T (-Real.sqrt τ, 0) ∈ K ∧
      {x | mfderiv (J D) R g x = 0} =
        {x | mfderiv (J D) R f x = 0} ∪ {T (Real.sqrt τ, 0), T (-Real.sqrt τ, 0)} ∧
      (∀ t ∈ ({Real.sqrt τ, -Real.sqrt τ} : Set ℝ),
        (g ∘ T) =ᶠ[𝓝 (t, (0 : E × V))]
          fun z => c + z.1^3 / 3 - τ * z.1 + quadraticMorseFunction z.2) ∧
      ∃ s r : ℝ, 0 < r ∧ s + r ^ 2 = g (T (Real.sqrt τ, 0)) ∧
        (∀ v : E, ‖v‖ ≤ r → (Real.sqrt τ, (v, (0 : V))) ∈ T.source ∧
          g (T (Real.sqrt τ, (v, 0))) = g (T (Real.sqrt τ, 0)) - ‖v‖ ^ 2) ∧
        ∃ γ : C(sphere (0 : E) 1, g ⁻¹' Iic s), ∃ q : g ⁻¹' Iic s,
          (∀ z, (γ z).val = T (Real.sqrt τ, (r • z.val, (0 : V)))) ∧
          γ.Homotopic (ContinuousMap.const _ q) := by
  obtain ⟨C, hC, hCut⟩ := exists_quantitative_radial_plateau
  obtain ⟨ρ, hρ, hBall⟩ := Metric.mem_nhds_iff.mp (T.open_source.mem_nhds h₀)
  let m := min (c - a) (b - c)
  have hm : 0 < m := lt_min (sub_pos.mpr hc.1) (sub_pos.mpr hc.2)
  let r := min (ρ^2 / 4) (m / 8)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrρ : r < ρ^2 := (min_le_left _ _).trans_lt (by nlinarith [sq_pos_of_pos hρ])
  have hrm : r ≤ m / 8 := min_le_right _ _
  let ε := min 1 (min (ρ / 2) (min (r / (4 * C)) (min (r / 16) (m / 8))))
  have hε : 0 < ε := lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hερ : ε ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεr : ε ≤ r / (4 * C) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεsmall : ε ≤ min (r / 16) (m / 8) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεr' : ε ≤ r / 16 := hεsmall.trans (min_le_left _ _)
  have hεm : ε ≤ m / 8 := hεsmall.trans (min_le_right _ _)
  let τ := (ε / 4)^2
  have hτ : 0 < τ := sq_pos_of_pos (by positivity)
  have hτ' : τ < (ε / 2)^2 := by dsimp [τ]; nlinarith [sq_pos_of_pos hε]
  obtain ⟨β, hβ, hβOff, hβSize, hLocal, hβDer⟩ :=
    exists_compact_cubic_birth_profile hε (min_le_left _ _) hτ hτ'
  obtain ⟨χ, hχ, hχRange, hχOne, hχOff, hχBound⟩ := hCut r hr
  have hχ₀ := hχOne 0 (by positivity : 0 ≤ r / 2)
  let D₀ := Icc (-ε) ε ×ˢ {v : E × V | morseTransverseRadiusSq v ≤ r}
  have hDomain : D₀ ⊆ T.source := by
    intro z hz
    apply hBall
    rw [mem_ball_zero_iff]
    change max ‖z.1‖ ‖z.2‖ < ρ
    rw [max_lt_iff]
    exact ⟨(Real.norm_eq_abs z.1).trans_lt (((abs_le.mpr hz.1).trans hερ).trans_lt (by linarith)),
      mem_ball_zero_iff.mp (morse_transverse_disk_subset_product_ball hρ hrρ hz.2)⟩
  let Δ (z : P E V) := β z.1 * χ (morseTransverseRadiusSq z.2)
  have hΔ : ContDiff ℝ ∞ Δ :=
    (hβ.comp contDiff_fst).mul (hχ.comp (contDiff_morseTransverseRadiusSq.comp contDiff_snd))
  have hΔZero (z : P E V) (hz : z ∉ D₀) : Δ z = 0 := by
    by_cases h : z.1 ∈ Icc (-ε) ε
    · have he : r ≤ morseTransverseRadiusSq z.2 :=
        (lt_of_not_ge (fun h' => hz ⟨h, h'⟩)).le
      simp [Δ, hχOff _ he]
    · simp [Δ, hβOff _ h]
  obtain ⟨g, hg, hK, hEq, hInChart⟩ :=
    exists_compact_chart_height_perturbation hf T hTi
      (isCompact_Icc.prod (isCompact_morse_transverse_disk r)) hDomain Δ hΔ hΔZero
  let K := T '' D₀
  have hKT : K ⊆ T.target := by rintro x ⟨z, hz, rfl⟩; exact T.map_source (hDomain hz)
  have hDiff (z : P E V) : |β z.1 * deriv χ (morseTransverseRadiusSq z.2)| < 1 := by
    rw [abs_mul]
    calc
      _ ≤ (2 * ε) * (C / r) :=
        mul_le_mul (hβSize _) (hχBound _) (abs_nonneg _) (by positivity)
      _ ≤ (2 * (r / (4 * C))) * (C / r) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp <;> norm_num
      _ < 1 := by norm_num
  let h (t : ℝ) := c + t
  have hSmooth : ContDiff ℝ ∞ h := contDiff_const.add contDiff_id
  have hSlope (t : ℝ) : deriv h t = 1 := ((hasDerivAt_id t).const_add c).deriv
  have hCrit (z : P E V) (hz : z ∈ T.source) :
      mfderiv (J D) R g (T z) = 0 ↔ z.2 = 0 ∧ z.1^2 = τ := by
    have hGerm : g ∘ T =ᶠ[𝓝 z] modifiedSeparableMorseHeight h β χ := by
      filter_upwards [T.open_source.eventually_mem hz] with w hw
      change g (T w) = _
      rw [hInChart w hw, hProfile w hw]
      rfl
    have he := fderiv_smooth_openChart_eq_zero_iff_mfderiv_eq_zero hg T.symm hTi hT (T.map_source hz)
    change fderiv ℝ (g ∘ T) (T.symm (T z)) = 0 ↔ _ at he
    rw [T.left_inv hz, hGerm.fderiv_eq] at he
    have hCoeffs := abs_lt.mp (hDiff z)
    rw [← he, fderiv_modifiedSeparableMorseHeight_eq_zero_iff (hSmooth.differentiable (by simp))
      (hβ.differentiable (by simp)) (hχ.differentiable (by simp)) hχ₀ z (fun _ => hCoeffs.2.ne)
      (fun _ => hCoeffs.1.ne'), hSlope, hβDer]
  have hSq : (Real.sqrt τ)^2 = τ := Real.sq_sqrt hτ.le
  have hSqrt : Real.sqrt τ < ε / 2 := (Real.sqrt_lt' (half_pos hε)).mpr hτ'
  have hAxis (t : ℝ) (ht : t ∈ ({Real.sqrt τ, -Real.sqrt τ} : Set ℝ)) :
      (t, (0 : E × V)) ∈ D₀ ∧ t ∈ Ioo (-(ε / 2)) (ε / 2) ∧ t^2 = τ := by
    have htAbs : |t| = Real.sqrt τ := by
      rcases mem_insert_iff.mp ht with he | he
      · rw [he, abs_of_nonneg (Real.sqrt_nonneg _)]
      · rw [mem_singleton_iff.mp he, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    have htSmall := htAbs.trans_lt hSqrt
    exact ⟨⟨abs_le.mp (htSmall.le.trans (by linarith)), by simpa [morseTransverseRadiusSq] using hr.le⟩,
      abs_lt.mp htSmall, by rw [← sq_abs t, htAbs, hSq]⟩
  have hOldRegular (z : P E V) (hz : z ∈ T.source) : mfderiv (J D) R f (T z) ≠ 0 := by
    have hNear : f ∘ T =ᶠ[𝓝 z] fun w => c + w.1 + quadraticMorseFunction w.2 :=
      (T.open_source.eventually_mem hz).mono hProfile
    intro hZero
    have he := (fderiv_smooth_openChart_eq_zero_iff_mfderiv_eq_zero hf T.symm hTi hT (T.map_source hz)).mpr hZero
    change fderiv ℝ (f ∘ T) (T.symm (T z)) = 0 at he
    rw [T.left_inv hz, hNear.fderiv_eq] at he
    have hF := fderiv_modifiedSeparableMorseHeight_ne_zero
      (E := E) (V := V) (h := h) (β := fun _ => 0) (χ := fun _ => 1)
      (hSmooth.differentiable (by simp)) (differentiable_const 0) (differentiable_const 1) rfl z
      (by simp) (by rw [hSlope, deriv_const, add_zero]; exact one_ne_zero)
    have hFun : modifiedSeparableMorseHeight (E := E) (V := V) h (fun _ => 0) (fun _ => 1) =
        (fun w => c + w.1 + quadraticMorseFunction w.2) := by
      funext w
      simp [modifiedSeparableMorseHeight, h]
    exact hF (hFun.symm ▸ he)
  have hAt (t : ℝ) (ht : t ∈ ({Real.sqrt τ, -Real.sqrt τ} : Set ℝ)) :
      mfderiv (J D) R g (T (t, 0)) = 0 := (hCrit _ (hDomain (hAxis t ht).1)).mpr ⟨rfl, (hAxis t ht).2.2⟩
  have hHeights (z : P E V) (hz : z ∈ D₀) :
      f (T z) ∈ Ioo a b ∧ g (T z) ∈ Ioo a b := by
    have hQ : |quadraticMorseFunction z.2| ≤ r := by
      apply abs_le.mpr
      have hR : ‖z.2.1‖^2 + ‖z.2.2‖^2 ≤ r := hz.2
      unfold quadraticMorseFunction
      constructor <;> nlinarith [sq_nonneg ‖z.2.1‖, sq_nonneg ‖z.2.2‖]
    have hB : |Δ z| ≤ 2 * ε := by
      change |β z.1 * χ (morseTransverseRadiusSq z.2)| ≤ 2 * ε
      rw [abs_mul, abs_of_nonneg (hχRange _).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hχRange _).2).trans (hβSize _)
    have hF := hProfile z (hDomain hz)
    have hG := hInChart z (hDomain hz)
    have hs := hz.1
    have hm₁ : m ≤ c - a := min_le_left _ _
    have hm₂ : m ≤ b - c := min_le_right _ _
    exact ⟨⟨by linarith [(abs_le.mp hQ).1, hs.1], by linarith [(abs_le.mp hQ).2, hs.2]⟩,
      ⟨by linarith [(abs_le.mp hQ).1, hs.1, (abs_le.mp hB).1],
        by linarith [(abs_le.mp hQ).2, hs.2, (abs_le.mp hB).2]⟩⟩
  refine ⟨g, K, τ, hτ, hg, hK, hKT, hEq, ?_, ?_, hDomain (hAxis _ (Or.inl rfl)).1,
    hDomain (hAxis _ (Or.inr rfl)).1, ⟨_, (hAxis _ (Or.inl rfl)).1, rfl⟩,
    ⟨_, (hAxis _ (Or.inr rfl)).1, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hHeights z hz).1
  · rintro _ ⟨z, hz, rfl⟩
    exact (hHeights z hz).2
  · ext x
    by_cases hx : x ∈ K
    · obtain ⟨z, hz, rfl⟩ := hx
      change mfderiv (J D) R g (T z) = 0 ↔
        mfderiv (J D) R f (T z) = 0 ∨ T z ∈ {T (Real.sqrt τ, 0), T (-Real.sqrt τ, 0)}
      rw [or_iff_right_of_imp (fun he => (hOldRegular z (hDomain hz) he).elim)]
      constructor
      · intro he
        obtain ⟨hz₂, hz₁⟩ := (hCrit z (hDomain hz)).mp he
        have he' : z.1 = Real.sqrt τ ∨ z.1 = -Real.sqrt τ := by
          have he₂ : (z.1 - Real.sqrt τ) * (z.1 + Real.sqrt τ) = 0 := by nlinarith
          rcases mul_eq_zero.mp he₂ with h | h
          · left; linarith
          · right; linarith
        rcases he' with he' | he'
        · exact Or.inl (congrArg T (Prod.ext he' hz₂))
        · exact Or.inr (congrArg T (Prod.ext he' hz₂))
      · rintro (he | he)
        · rw [show T z = T (Real.sqrt τ, 0) from he]
          exact hAt _ (Or.inl rfl)
        · rw [show T z = T (-Real.sqrt τ, 0) from he]
          exact hAt _ (Or.inr rfl)
    · have he : g =ᶠ[𝓝 x] f := (hK.isClosed.isOpen_compl.eventually_mem hx).mono hEq
      have hNo : x ∉ ({T (Real.sqrt τ, 0), T (-Real.sqrt τ, 0)} : Set M) := by
        rintro (h | h)
        · exact hx ⟨_, (hAxis _ (Or.inl rfl)).1, h.symm⟩
        · exact hx ⟨_, (hAxis _ (Or.inr rfl)).1, h.symm⟩
      change mfderiv (J D) R g x = 0 ↔ mfderiv (J D) R f x = 0 ∨ _
      rw [mfderiv_toModel_eq_of_eventuallyEq he, or_iff_left hNo]
      rfl
  · intro t ht
    have htChart := (hAxis t ht).1
    have htTime := (hAxis t ht).2.1
    have hR : IsOpen (morseTransverseRadiusSq ⁻¹' Iio (r / 2) : Set (E × V)) :=
      isOpen_Iio.preimage contDiff_morseTransverseRadiusSq.continuous
    have hR₀ : (0 : E × V) ∈ morseTransverseRadiusSq ⁻¹' Iio (r / 2) :=
      show morseTransverseRadiusSq (0 : E × V) < r / 2 by simpa [morseTransverseRadiusSq] using half_pos hr
    filter_upwards [T.open_source.eventually_mem (hDomain htChart),
      (isOpen_Ioo.prod hR).eventually_mem (show (t, (0 : E × V)) ∈ _ from ⟨htTime, hR₀⟩)] with z hz hNear
    change g (T z) = _
    rw [hInChart z hz, hProfile z hz]
    change c + z.1 + quadraticMorseFunction z.2 + β z.1 * χ (morseTransverseRadiusSq z.2) = _
    have hs : morseTransverseRadiusSq z.2 < r / 2 := hNear.2
    rw [hχOne _ hs.le, mul_one]
    linarith [hLocal z.1 hNear.1]


  · let l := -(3 / 2) * ε
    let u := Real.sqrt τ
    let s := c - ε / 2
    let R := Real.sqrt (r / 4)
    let f₀ (t : ℝ) := c + t + β t
    have huEq : u = ε / 4 := Real.sqrt_sq (by positivity)
    have hU : 0 < u := Real.sqrt_pos.mpr hτ
    have hlu : l ≤ u := (show l ≤ 0 by dsimp [l]; linarith).trans hU.le
    have hle : u ≤ ε := by rw [huEq]; linarith
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hRSq : R ^ 2 = r / 4 := Real.sq_sqrt (by positivity)
    have hDomain' (t : ℝ) (ht : t ∈ Icc l u) (v : E) (hv : ‖v‖ ≤ R) : (t, (v, (0 : V))) ∈ T.source := by
      apply hBall
      rw [mem_ball_zero_iff]
      change max ‖t‖ ‖(v, (0 : V))‖ < ρ
      rw [max_lt_iff, Real.norm_eq_abs, Prod.norm_def, norm_zero]
      have hT₁ : |t| ≤ (3 / 2) * ε := by
        apply abs_le.mpr
        have hLower := ht.1
        dsimp [l] at hLower
        exact ⟨by linarith, ht.2.trans (hle.trans (by linarith))⟩
      have hT₂ : (3 / 2) * ε < ρ := by linarith
      have hRad : R < ρ := by
        apply lt_of_pow_lt_pow_left₀ (by positivity : 0 ≤ ρ) (n := 2)
        rw [hRSq]
        linarith
      exact ⟨hT₁.trans_lt hT₂, max_lt (hv.trans_lt hRad) hρ⟩
    have hHeight' (t : ℝ) (ht : t ∈ Icc l u) (v : E) (hv : ‖v‖ ≤ R) :
        g (T (t, (v, (0 : V)))) = f₀ t - ‖v‖ ^ 2 := by
      have hIn := hDomain' t ht v hv
      have hSz : morseTransverseRadiusSq (v, (0 : V)) ≤ r / 2 := by
        have hV := pow_le_pow_left₀ (norm_nonneg v) hv 2
        rw [hRSq] at hV
        change ‖v‖ ^ 2 + ‖(0 : V)‖ ^ 2 ≤ r / 2
        simp
        linarith
      rw [hInChart _ hIn, hProfile _ hIn]
      simp [Δ, f₀, quadraticMorseFunction, hχOne _ hSz]
      ring
    have hCritHeight : g (T (u, (0 : E × V))) = f₀ u := by
      change g (T (u, ((0 : E), (0 : V)))) = f₀ u
      rw [hHeight' u ⟨hlu, le_rfl⟩ 0 (by simpa using hR)]
      simp
    have hUβ : β u = u^3 / 3 - τ * u - u := by
      linarith [hLocal u (hAxis _ (Or.inl rfl)).2.1]
    have hτLe : τ ≤ 1 := by
      dsimp [τ]
      have h := pow_le_pow_left₀ (show 0 ≤ ε / 4 by positivity)
        (show ε / 4 ≤ 1 by linarith [min_le_left (1 : ℝ) (min (ρ / 2) (min (r / (4 * C)) (min (r / 16) (m / 8))))]) 2
      simpa using h
    have hGap : 0 < f₀ u - s := by
      have hτu : τ * u ≤ u := mul_le_of_le_one_left hU.le hτLe
      have hCube : 0 ≤ u^3 / 3 := by positivity
      dsimp [f₀, s]
      rw [hUβ]
      linarith [huEq]
    have hGapSmall : f₀ u - s ≤ r / 4 := by
      have hBound := abs_le.mp (hβSize u)
      dsimp [f₀, s]
      linarith [hle, hεr']
    let r₀ := Real.sqrt (f₀ u - s)
    have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr hGap
    have hr₀R : r₀ ≤ R := Real.sqrt_le_sqrt hGapSmall
    have hr₀Sq : r₀ ^ 2 = f₀ u - s := Real.sq_sqrt hGap.le
    have hWall (t : ℝ) (ht : t ∈ Icc l u) : f₀ t - R ^ 2 ≤ s := by
      have hBound := abs_le.mp (hβSize t)
      dsimp [f₀, s]
      rw [hRSq]
      linarith [ht.2.trans hle, hεr']
    have hLβ : β l = 0 := hβOff l (by
      intro h
      have h' := h.1
      dsimp [l] at h'
      linarith)
    have hFinish : f₀ l ≤ s := by
      dsimp [f₀, s]
      rw [hLβ]
      dsimp [l]
      linarith
    obtain ⟨γ, q, hγ, hHom⟩ := exists_nullhomotopic_attaching_sphere_in_separable_sublevel
      g T f₀ hlu hr₀.le hr₀R hDomain' hHeight' (by rw [hr₀Sq]; linarith) hWall hFinish
    refine ⟨s, r₀, hr₀, ?_, ?_, γ, q, hγ, hHom⟩
    · rw [hCritHeight, hr₀Sq]
      ring
    · intro v hv
      exact ⟨hDomain' u ⟨hlu, le_rfl⟩ v (hv.trans hr₀R),
        (hHeight' u ⟨hlu, le_rfl⟩ v (hv.trans hr₀R)).trans (by rw [hCritHeight])⟩

set_option maxHeartbeats 8300000 in
/-- Insert a compactly supported cubic birth in a regular separable
height chart, with the exact cubic germs at the new critical points. -/
theorem exists_birth_in_separable_regular_height_chart
    (f : M → ℝ) (hf : ContMDiff (J D) R ∞ f)
    (T : OpenPartialHomeomorph (P E V) M)
    (hT : ContMDiffOn (J (P E V)) (J D) ∞ T T.source)
    (hTi : ContMDiffOn (J D) (J (P E V)) ∞ T.symm T.target)
    (h₀ : (0 : P E V) ∈ T.source)
    {a b c : ℝ} (hc : c ∈ Ioo a b)
    (hProfile : ∀ z ∈ T.source, f (T z) = c + z.1 + quadraticMorseFunction z.2) :
    ∃ (g : M → ℝ) (K : Set M) (τ : ℝ), 0 < τ ∧ ContMDiff (J D) R ∞ g ∧
      IsCompact K ∧ K ⊆ T.target ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo a b) ∧ MapsTo g K (Ioo a b) ∧
      (Real.sqrt τ, (0 : E × V)) ∈ T.source ∧ (-Real.sqrt τ, (0 : E × V)) ∈ T.source ∧
      T (Real.sqrt τ, 0) ∈ K ∧ T (-Real.sqrt τ, 0) ∈ K ∧
      {x | mfderiv (J D) R g x = 0} =
        {x | mfderiv (J D) R f x = 0} ∪ {T (Real.sqrt τ, 0), T (-Real.sqrt τ, 0)} ∧
      (∀ t ∈ ({Real.sqrt τ, -Real.sqrt τ} : Set ℝ),
        (g ∘ T) =ᶠ[𝓝 (t, (0 : E × V))]
          fun z => c + z.1^3 / 3 - τ * z.1 + quadraticMorseFunction z.2) := by
  obtain ⟨g, K, τ, hτ, hg, hK, hKT, hEq, hFK, hGK, hX, hY, hxK, hyK, hCrit, hGerm, _⟩ :=
    exists_birth_with_null_attaching_sphere_in_separable_regular_height_chart f hf T hT hTi h₀ hc hProfile
  exact ⟨g, K, τ, hτ, hg, hK, hKT, hEq, hFK, hGK, hX, hY, hxK, hyK, hCrit, hGerm⟩

end

end Uniruledness.AbelianCover
