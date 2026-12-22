import Uniruledness.AbelianCover.RegularLevelMapLimitAvoidance
import Uniruledness.AbelianCover.IndexOneMorseFlowIsolation
import Uniruledness.AbelianCover.SmoothMorseSphereTransport

/-! A regular-strip perturbation can isolate an entire descending
Morse sphere from lower backward sheets of sufficiently small dimension. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := J ℝ
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {I M D E : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

set_option maxHeartbeats 11000000 in
/-- Eliminate all trajectories from the chosen lower critical points to
an upper critical point, using its whole stable sphere on a regular
reference level. Earlier forward basins are preserved exactly. -/
theorem exists_gradientFlow_isolating_morse_stable_sphere_from_lower_basins
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (A : CompactGradientLikeFlow (D := I → ℝ) f)
    {l a₀ a₁ a₂ b u : ℝ} (hl : l < a₀) (ha₀ : a₀ < a₁) (ha₁ : a₁ < a₂)
    (ha₂ : a₂ < b) (hb : b < u)
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hPos : ∀ x, f x ∈ Icc l u → (0 : ℝ) < mfderiv (J (I → ℝ)) R f x (A.field x))
    {d : ℕ} (L : RegularLevelAtlas (I := I) f b d)
    (c : OpenPartialHomeomorph M (D × E)) {q : M} (h₀ : c q = 0)
    (hci : ContMDiffOn (J (D × E)) (J (I → ℝ)) ∞ c.symm c.target)
    {U : Set M} (hU : IsOpen U) (hqU : q ∈ U) (hUS : U ⊆ c.source)
    (hModel : ∀ z : D × E, ∀ {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
      (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ c.target ∧ c.symm (quadraticMorseGradientFlow t z) ∈ U) →
      ∀ t ∈ Ioo a b, A.flow (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z))
    {k : ℕ} (hDim : finrank ℝ D = k + 1)
    {r R₀ : ℝ} (hr : 0 < r) (hrR : r < R₀) (hbq : b < f q)
    (hBall : ∀ z ∈ ball (0 : D × E) R₀, z ∈ c.target ∧ c.symm z ∈ U)
    (hLevel : ∀ v : sphere (0 : D) r, f (c.symm (v.val, 0)) = b)
    (P : Set M) [Countable P] (hPB : P ⊆ f ⁻¹' Iio b)
    (hSheets : ∀ p : P, ∀ G : Opens M,
      ∃ n : ℕ, k + n < d + 1 ∧ ∃ (B : ℕ → Opens (Euc n)) (j : ∀ i, B i → G),
        (∀ i, ContMDiff (J (Euc n)) (J (I → ℝ)) ∞ (j i)) ∧
        {x : G | Tendsto (fun t => A.flow (x.val, t)) atBot (𝓝 p.val)} = ⋃ i, range (j i)) :
    ∃ G : CompactGradientLikeFlow (D := I → ℝ) f,
      (∀ x, mfderiv (J (I → ℝ)) R f x (G.field x) = mfderiv (J (I → ℝ)) R f x (A.field x)) ∧
      (∀ x, f x ∉ Icc a₁ a₂ → G.field x = A.field x) ∧
      (∀ x p, f p < a₁ → Tendsto (fun t => G.flow (x, t)) atTop (𝓝 p) →
        ∀ t, A.flow (x, t) = G.flow (x, t)) ∧
      ∀ x p, p ∈ P → Tendsto (fun t => G.flow (x, t)) atTop (𝓝 q) →
        ¬ Tendsto (fun t => G.flow (x, t)) atBot (𝓝 p) := by
  let N := {x : M // f x = b}
  let := L.chartedSpace
  let := L.isManifold
  let : Fact (finrank ℝ D = k + 1) := ⟨hDim⟩
  let : Nontrivial D := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ D)
  let Sphere := sphere (0 : D) 1
  have hS (v : Sphere) : ‖r • v.val‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.mp v.property, mul_one]
  let scale (v : Sphere) : sphere (0 : D) r := ⟨r • v.val, mem_sphere_zero_iff_norm.mpr (hS v)⟩
  let e (v : Sphere) : N := ⟨c.symm (r • v.val, 0), hLevel (scale v)⟩
  have hTarget (v : Sphere) : (r • v.val, (0 : E)) ∈ c.target := by
    apply (hBall _ ?_).1
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, hS, max_eq_left hr.le]
    exact hrR
  have he : ContMDiff (𝓡 k) (J (Fin d → ℝ)) ∞ e := by
    apply (L.contMDiff_into_iff (𝓡 k) e).mpr
    exact hci.comp_contMDiff
      ((contMDiff_and_mfderiv_injective_scaled_unitSphere (n := k) hr).1.prodMk_space contMDiff_const) hTarget
  have hNonempty : Nonempty Sphere := ((NormedSpace.sphere_nonempty (E := D) (x := 0) (r := 1)).mpr zero_le_one).to_subtype
  let : Nonempty N := hNonempty.map e
  obtain ⟨G, hSlope, hEq, hForw, hAvoid⟩ :=
    exists_gradientFlow_avoiding_backward_sheets_on_reference_map f hf A hl ha₀ ha₁ ha₂ hb hK hPos L P
      (fun p K => by simpa only [finrank_euclideanSpace_fin] using hSheets p K) e he
  refine ⟨G, hSlope, hEq, ?_, ?_⟩
  · intro x p hp hx
    exact eq_gradientFlows_of_forward_limit_below_unchanged_height f hf A.field G.field A.flow G.flow
      (A.smooth_field.of_le (by simp)) G.smooth_flow.continuous A.flow_zero G.flow_zero A.integral_curve G.integral_curve
      G.nonnegative_height (fun x hx => hEq x (fun h => hx.not_ge h.1)) hp hx
  · intro x p hp hq hpLim
    obtain ⟨t, ht⟩ := exists_orbit_hit_between_limit_heights f hf.continuous G.flow G.smooth_flow.continuous
      (hPB hp) hbq hpLim hq
    let y : N := ⟨G.flow (x, t), ht⟩
    have hyQ := (hForw y q).mp (tendsto_atTop_orbit_of_time_shift G.flow G.flow_add hq t)
    have hyP := tendsto_atBot_orbit_of_time_shift G.flow G.flow_add hpLim t
    have hyNe : y.val ≠ q := fun h => hbq.ne (ht.symm.trans (congrArg f h))
    obtain ⟨s, v, hv⟩ := exists_morseGradientFlow_meets_negative_sphere c A.flow A.flow_zero A.flow_add
      hU hUS hModel hqU h₀ hyQ hyNe hr hrR hBall
    have hRef (w : M) (hw : f w = b) : (0 : ℝ) < mfderiv (J (I → ℝ)) R f w (A.field w) :=
      hPos w (hw.symm ▸ ⟨(hl.trans (ha₀.trans (ha₁.trans ha₂))).le, hb.le⟩)
    have hs : s = 0 := eq_orbit_times_of_same_regular_height f hf A.field A.flow A.integral_curve
      A.nonnegative_height hRef y.val ((congrArg f hv).trans (hLevel v)) (by rw [A.flow_zero, y.property])
    rw [hs, A.flow_zero] at hv
    let w : Sphere := ⟨r⁻¹ • v.val, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), mem_sphere_zero_iff_norm.mp v.property,
        inv_mul_cancel₀ hr.ne'])⟩
    have hw : r • w.val = v.val := by change r • (r⁻¹ • v.val) = v.val; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have heq : y = e w := Subtype.ext (by change y.val = c.symm (r • w.val, 0); rw [hw]; exact hv)
    exact hAvoid w p hp (heq ▸ hyP)

end

end Uniruledness.AbelianCover
