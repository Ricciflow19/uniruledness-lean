import Uniruledness.AbelianCover.CompactOrbitChartGluing
import Uniruledness.AbelianCover.QuadraticMorseHeightTransport
import Mathlib.Topology.MetricSpace.Thickening

/-! Glue the central quadratic Morse chart to a chart
transported along the outer part of the descending disk. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E V D : Type} {M : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [T2Space M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)

private theorem dist_to_radial_sphere_point {x : E} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ sphere (0 : E) r, dist x y = |‖x‖ - r| := by
  let s := r / ‖x‖
  let y := s • x
  have hn := norm_pos_iff.mpr hx
  have hs := div_nonneg hr.le hn.le
  have hnY : ‖y‖ = r := by
    change ‖s • x‖ = _
    rw [norm_smul, Real.norm_of_nonneg hs]
    exact div_mul_cancel₀ r hn.ne'
  refine ⟨y, mem_sphere_zero_iff_norm.mpr hnY, ?_⟩
  rw [dist_eq_norm, show x - y = (1 - s) • x by simp [y, sub_smul]]
  rw [norm_smul, Real.norm_eq_abs, ← abs_of_nonneg hn.le, ← abs_mul]
  congr 1
  rw [sub_mul, one_mul, abs_of_nonneg hn.le, show s * ‖x‖ = r from div_mul_cancel₀ r hn.ne']

set_option maxHeartbeats 5800000 in
/-- If two quadratic charts have the same germs along a
reference sphere in the negative disk, glue them about
a compact subset of the negative eigenspace on which
the inner and outer charts cover the zero section. -/
theorem exists_glued_quadratic_morse_chart_over_compact_negative_set
    (f : M → ℝ) (a : ℝ) {r : ℝ} (hr : 0 < r)
    {B : Set E} (hB : IsCompact B) (hZeroB : (0 : E) ∈ B)
    (T₀ T₁ : OpenPartialHomeomorph (E × V) M)
    (hT₀ : ContMDiffOn (Model (E × V)) (Model D) ∞ T₀ T₀.source)
    (hTi₀ : ContMDiffOn (Model D) (Model (E × V)) ∞ T₀.symm T₀.target)
    (hT₁ : ContMDiffOn (Model (E × V)) (Model D) ∞ T₁ T₁.source)
    (hTi₁ : ContMDiffOn (Model D) (Model (E × V)) ∞ T₁.symm T₁.target)
    (hH₀ : ∀ z ∈ T₀.source, f (T₀ z) = quadraticMorseHeight a z)
    (hH₁ : ∀ z ∈ T₁.source, f (T₁ z) = quadraticMorseHeight a z)
    (h₀ : ∀ x : E, ‖x‖ ≤ r → (x, (0 : V)) ∈ T₀.source)
    (h₁ : ∀ x ∈ B, r ≤ ‖x‖ → (x, (0 : V)) ∈ T₁.source)
    (hGerm : ∀ x : E, ‖x‖ = r → (T₀ : E × V → M) =ᶠ[𝓝 (x, 0)] T₁) :
    ∃ ρ > 0, ∃ T : OpenPartialHomeomorph (E × V) M,
      B ×ˢ closedBall (0 : V) ρ ⊆ T.source ∧
      ContMDiffOn (Model (E × V)) (Model D) ∞ T T.source ∧
      ContMDiffOn (Model D) (Model (E × V)) ∞ T.symm T.target ∧
      (∀ z ∈ T.source, f (T z) = quadraticMorseHeight a z) ∧
      (T : E × V → M) =ᶠ[𝓝 0] T₀ ∧
      ∀ z ∈ T.source,
        (z ∈ T₀.source ∧ (T : E × V → M) =ᶠ[𝓝 z] T₀) ∨
        (z ∈ T₁.source ∧ (T : E × V → M) =ᶠ[𝓝 z] T₁) := by
  classical
  let S := sphere (0 : E) r ×ˢ ({0} : Set V)
  let O := interior {z : E × V | T₀ z = T₁ z}
  have hS : IsCompact S := (isCompact_sphere _ _).prod isCompact_singleton
  have hSO : S ⊆ O := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change y = 0 at hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (hGerm x (mem_sphere_zero_iff_norm.mp hx))
  obtain ⟨ε, hε, hThick⟩ := hS.exists_thickening_subset_open isOpen_interior hSO
  let δ := min (ε / 2) (r / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hr)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδr : δ < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  let U₀ := T₀.source ∩ ({x : E | ‖x‖ < r + δ} ×ˢ ball (0 : V) δ)
  let U₁ := T₁.source ∩ ({x : E | r - δ < ‖x‖} ×ˢ ball (0 : V) δ)
  have hCompat : EqOn T₀ T₁ (U₀ ∩ U₁) := by
    rintro ⟨x, y⟩ ⟨hL, hR⟩
    have hxLow : r - δ < ‖x‖ := hR.2.1
    have hxHigh : ‖x‖ < r + δ := hL.2.1
    have hxNe : x ≠ 0 := norm_pos_iff.mp ((sub_pos.mpr hδr).trans hxLow)
    obtain ⟨z, hz, hdist⟩ := dist_to_radial_sphere_point hxNe hr
    have hNear : dist (x, y) (z, (0 : V)) < δ := by
      rw [Prod.dist_eq, max_lt_iff, hdist, dist_zero_right, abs_lt]
      exact ⟨⟨by linarith, by linarith⟩, mem_ball_zero_iff.mp hL.2.2⟩
    have he : (x, y) ∈ thickening ε S :=
      mem_thickening_iff.mpr ⟨(z, 0), ⟨hz, mem_singleton _⟩, hNear.trans hδε⟩
    exact interior_subset (hThick he)
  let A : Bool → OpenPartialHomeomorph (E × V) M
    | false => T₀
    | true => T₁
  let P : Bool → Set (E × V)
    | false => U₀
    | true => U₁
  have hP (i : Bool) : IsOpen (P i) := by
    cases i
    · exact T₀.open_source.inter ((isOpen_lt continuous_norm continuous_const).prod isOpen_ball)
    · exact T₁.open_source.inter ((isOpen_lt continuous_const continuous_norm).prod isOpen_ball)
  have hPT (i : Bool) : P i ⊆ (A i).source := by cases i <;> exact inter_subset_left
  have hA (i : Bool) : ContMDiffOn (Model (E × V)) (Model D) ∞ (A i) (A i).source := by
    cases i
    · exact hT₀
    · exact hT₁
  have hAi (i : Bool) : ContMDiffOn (Model D) (Model (E × V)) ∞ (A i).symm (A i).target := by
    cases i
    · exact hTi₀
    · exact hTi₁
  have hAgree (i j : Bool) : EqOn (A i) (A j) (P i ∩ P j) := by
    cases i <;> cases j
    · exact fun _ _ => rfl
    · exact hCompat
    · exact fun z hz => (hCompat ⟨hz.2, hz.1⟩).symm
    · exact fun _ _ => rfl
  let γ (x : E) := if ‖x‖ ≤ r then T₀ (x, 0) else T₁ (x, 0)
  have hIn₀ (x : E) (hx : ‖x‖ ≤ r) : (x, (0 : V)) ∈ U₀ :=
    ⟨h₀ x hx, hx.trans_lt (lt_add_of_pos_right _ hδ), mem_ball_self hδ⟩
  have hIn₁ (x : E) (hx : x ∈ B) (hR : r ≤ ‖x‖) : (x, (0 : V)) ∈ U₁ :=
    ⟨h₁ x hx hR, (sub_lt_self _ hδ).trans_le hR, mem_ball_self hδ⟩
  have hCover (x : E) (hx : x ∈ B) : ∃ i, (x, (0 : V)) ∈ P i := by
    by_cases h : ‖x‖ ≤ r
    · exact ⟨false, hIn₀ x h⟩
    · exact ⟨true, hIn₁ x hx (le_of_not_ge h)⟩
  have hCenter (i : Bool) (x : E) (hx : x ∈ B) (hz : (x, (0 : V)) ∈ P i) :
      A i (x, 0) = γ x := by
    by_cases h : ‖x‖ ≤ r
    · exact (hAgree i false ⟨hz, hIn₀ x h⟩).trans (if_pos h).symm
    · exact (hAgree i true ⟨hz, hIn₁ x hx (le_of_not_ge h)⟩).trans (if_neg h).symm
  have hCenterHeight (x : E) (hx : x ∈ B) : f (γ x) = a - ‖x‖ ^ 2 := by
    by_cases h : ‖x‖ ≤ r
    · change f (if ‖x‖ ≤ r then T₀ (x, 0) else T₁ (x, 0)) = _
      rw [if_pos h, hH₀ _ (h₀ x h)]
      simp [quadraticMorseHeight, quadraticMorseFunction, sub_eq_add_neg]
    · change f (if ‖x‖ ≤ r then T₀ (x, 0) else T₁ (x, 0)) = _
      rw [if_neg h, hH₁ _ (h₁ x hx (le_of_not_ge h))]
      simp [quadraticMorseHeight, quadraticMorseFunction, sub_eq_add_neg]
  have hInj : InjOn γ B := by
    intro x hx y hy he
    have hn : ‖x‖ = ‖y‖ := by
      have heq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
        have hv := congrArg f he
        rw [hCenterHeight x hx, hCenterHeight y hy] at hv
        linarith
      simpa only [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (norm_nonneg y)] using congrArg Real.sqrt heq
    by_cases h : ‖x‖ ≤ r
    · have h' : ‖y‖ ≤ r := hn ▸ h
      have he' := (if_pos h : γ x = T₀ (x, 0)).symm.trans (he.trans (if_pos h' : γ y = T₀ (y, 0)))
      exact congrArg Prod.fst (T₀.injOn (h₀ x h) (h₀ y h') he')
    · have h' : ¬ ‖y‖ ≤ r := hn ▸ h
      have he' := (if_neg h : γ x = T₁ (x, 0)).symm.trans (he.trans (if_neg h' : γ y = T₁ (y, 0)))
      exact congrArg Prod.fst (T₁.injOn (h₁ x hx (le_of_not_ge h))
        (h₁ y hy (le_of_not_ge h')) he')
  obtain ⟨ρ, U, T, hρ, _, hBU, hSrc, hPart, hT, hTi, _, hPatch⟩ :=
    exists_glued_chart_along_compact_zero_section_of_model (Model (E × V)) A P hP hPT hA hAi
      hAgree hB γ hInj hCover hCenter
  have hIn : B ×ˢ closedBall (0 : V) (ρ / 2) ⊆ T.source :=
    hSrc.symm ▸ prod_mono hBU (closedBall_subset_ball (half_lt_self hρ))
  refine ⟨ρ / 2, half_pos hρ, T, hIn, hT, hTi, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hPart hz)
    rw [hPatch j ⟨hz, hj⟩]
    cases j
    · exact hH₀ z (hPT false hj)
    · exact hH₁ z (hPT true hj)
  · have hAt : (0 : E × V) ∈ T.source := hIn
      ⟨hZeroB, mem_closedBall_self (half_pos hρ).le⟩
    have hAt' : (0 : E × V) ∈ P false := hIn₀ 0 (by simpa using hr.le)
    filter_upwards [T.open_source.eventually_mem hAt, (hP false).eventually_mem hAt'] with z hz hz'
    exact hPatch false ⟨hz, hz'⟩
  · intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hPart hz)
    have hEq : (T : E × V → M) =ᶠ[𝓝 z] A j := by
      filter_upwards [T.open_source.eventually_mem hz, (hP j).eventually_mem hj] with u hu hPu
      exact hPatch j ⟨hu, hPu⟩
    cases j
    · exact Or.inl ⟨hPT false hj, hEq⟩
    · exact Or.inr ⟨hPT true hj, hEq⟩

/-- If two quadratic charts have the same germs along a
reference sphere in the negative disk, glue them to a
quadratic chart about the whole compact negative disk. -/
theorem exists_glued_quadratic_morse_disk_chart
    (f : M → ℝ) (a : ℝ) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (T₀ T₁ : OpenPartialHomeomorph (E × V) M)
    (hT₀ : ContMDiffOn (Model (E × V)) (Model D) ∞ T₀ T₀.source)
    (hTi₀ : ContMDiffOn (Model D) (Model (E × V)) ∞ T₀.symm T₀.target)
    (hT₁ : ContMDiffOn (Model (E × V)) (Model D) ∞ T₁ T₁.source)
    (hTi₁ : ContMDiffOn (Model D) (Model (E × V)) ∞ T₁.symm T₁.target)
    (hH₀ : ∀ z ∈ T₀.source, f (T₀ z) = quadraticMorseHeight a z)
    (hH₁ : ∀ z ∈ T₁.source, f (T₁ z) = quadraticMorseHeight a z)
    (h₀ : ∀ x : E, ‖x‖ ≤ r → (x, (0 : V)) ∈ T₀.source)
    (h₁ : ∀ x : E, r ≤ ‖x‖ → ‖x‖ ≤ R → (x, (0 : V)) ∈ T₁.source)
    (hGerm : ∀ x : E, ‖x‖ = r → (T₀ : E × V → M) =ᶠ[𝓝 (x, 0)] T₁) :
    ∃ ρ > 0, ∃ T : OpenPartialHomeomorph (E × V) M,
      closedBall (0 : E) R ×ˢ closedBall (0 : V) ρ ⊆ T.source ∧
      ContMDiffOn (Model (E × V)) (Model D) ∞ T T.source ∧
      ContMDiffOn (Model D) (Model (E × V)) ∞ T.symm T.target ∧
      (∀ z ∈ T.source, f (T z) = quadraticMorseHeight a z) ∧
      (T : E × V → M) =ᶠ[𝓝 0] T₀ ∧
      ∀ z ∈ T.source,
        (z ∈ T₀.source ∧ (T : E × V → M) =ᶠ[𝓝 z] T₀) ∨
        (z ∈ T₁.source ∧ (T : E × V → M) =ᶠ[𝓝 z] T₁) :=
  exists_glued_quadratic_morse_chart_over_compact_negative_set f a hr
    (isCompact_closedBall _ _) (mem_closedBall_self (hr.le.trans hrR)) T₀ T₁
    hT₀ hTi₀ hT₁ hTi₁ hH₀ hH₁ h₀ (fun x hx hNorm => h₁ x hNorm (mem_closedBall_zero_iff.mp hx)) hGerm

end

end Uniruledness.AbelianCover
