import Uniruledness.AbelianCover.SmoothManifoldLocalFlow
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime

/-! Globally defined smooth flows for compactly supported vector fields. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev FlowModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (Model E).prod (Model ℝ)

private theorem exists_manifoldLocalFlow_on_rectangle (W : ∀ x : M, TangentSpace (Model E) x)
    (hW : ContMDiff (Model E) ((Model E).prod (Model E)) ∞ (fun y => TotalSpace.mk' E y (W y))) (p : M) :
    ∃ O : Set M, IsOpen O ∧ p ∈ O ∧ ∃ ε > 0, ∃ Φ : M × ℝ → M,
      (∀ q ∈ O ×ˢ Ioo (-ε) ε, ContMDiffAt (FlowModel E) (Model E) ∞ Φ q) ∧
      (∀ x ∈ O, Φ (x, 0) = x) ∧
      ∀ x ∈ O, IsMIntegralCurveOn (I := Model E) (fun t => Φ (x, t)) W (Ioo (-ε) ε) := by
  obtain ⟨Φ, hΦ, hCurve⟩ := exists_manifoldLocalFlow W hW p
  obtain ⟨U, V, hU, hp, hV, h0, hRect⟩ := mem_nhds_prod_iff'.mp (hΦ.and hCurve)
  obtain ⟨ε, hε, hI⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds h0)
  have hTime : Ioo (-ε) ε ⊆ V := by
    have hBall : Metric.ball (0 : ℝ) ε = Ioo (-ε) ε := by
      rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact hBall ▸ hI
  refine ⟨U, hU, hp, ε, hε, Φ, ?_, ?_, ?_⟩
  · intro q hq
    exact (hRect ⟨hq.1, hTime hq.2⟩).1
  · intro x hx
    exact (hRect (show (x, (0 : ℝ)) ∈ U ×ˢ V from ⟨hx, h0⟩)).2.1
  · intro x hx t ht
    exact (hRect (show (x, t) ∈ U ×ˢ V from ⟨hx, hTime ht⟩)).2.2.hasMFDerivWithinAt

/-- A compact set admits a uniform positive local time for jointly
smooth flows at initial points in that set. -/
theorem exists_uniform_manifoldLocalFlow_on_compact (W : ∀ x : M, TangentSpace (Model E) x)
    (hW : ContMDiff (Model E) ((Model E).prod (Model E)) ∞ (fun y => TotalSpace.mk' E y (W y)))
    {K : Set M} (hK : IsCompact K) :
    ∃ ε > 0, ∀ p ∈ K, ∃ O : Set M, IsOpen O ∧ p ∈ O ∧ ∃ Φ : M × ℝ → M,
      (∀ q ∈ O ×ˢ Ioo (-ε) ε, ContMDiffAt (FlowModel E) (Model E) ∞ Φ q) ∧
      (∀ x ∈ O, Φ (x, 0) = x) ∧
      ∀ x ∈ O, IsMIntegralCurveOn (I := Model E) (fun t => Φ (x, t)) W (Ioo (-ε) ε) := by
  classical
  choose U hU hP ε hε Φ hSm hZero hFlow using exists_manifoldLocalFlow_on_rectangle W hW
  have hCover : K ⊆ ⋃ p, U p := fun p _ => mem_iUnion.mpr ⟨p, hP p⟩
  obtain ⟨X, hX⟩ := hK.elim_finite_subcover U hU hCover
  have hLower (Y : Finset M) : ∃ δ > 0, ∀ p ∈ Y, δ ≤ ε p := by
    induction Y using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert y Y _ hIH =>
      obtain ⟨d, hd, hD⟩ := hIH
      refine ⟨min d (ε y), lt_min hd (hε y), ?_⟩
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hD p hp)
  obtain ⟨δ, hδ, hδX⟩ := hLower X
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  obtain ⟨p, hp⟩ := mem_iUnion.mp (hX hx)
  obtain ⟨hpX, hxU⟩ := mem_iUnion.mp hp
  have hSub : Ioo (-δ) δ ⊆ Ioo (-(ε p)) (ε p) :=
    Ioo_subset_Ioo (neg_le_neg (hδX p hpX)) (hδX p hpX)
  exact ⟨U p, hU p, hxU, Φ p, fun _ h => hSm p _ ⟨h.1, hSub h.2⟩,
    hZero p, fun y hy => (hFlow p y hy).mono hSub⟩

variable [T2Space M]

set_option maxHeartbeats 4000000 in
/-- A smooth vector field that vanishes off a compact set has a
globally defined flow, jointly smooth in the initial point and time. -/
theorem exists_smooth_manifoldFlow_of_compact_support
    (W : ∀ x : M, TangentSpace (Model E) x)
    (hW : ContMDiff (Model E) ((Model E).prod (Model E)) ∞ (fun y => TotalSpace.mk' E y (W y)))
    {K : Set M} (hK : IsCompact K) (hOff : ∀ p ∉ K, W p = 0) :
    ∃ Φ : M × ℝ → M,
      ContMDiff (FlowModel E) (Model E) ∞ Φ ∧
      (∀ p, Φ (p, 0) = p) ∧
      (∀ p, IsMIntegralCurve (I := Model E) (fun t => Φ (p, t)) W) ∧
      ∀ p s t, Φ (p, s + t) = Φ (Φ (p, s), t) := by
  have hW₁ := hW.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  obtain ⟨ε, hε, hCharts⟩ := exists_uniform_manifoldLocalFlow_on_compact W hW hK
  have hShort (x : M) : ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn (I := Model E) γ W (Ioo (-ε) ε) := by
    by_cases hx : x ∈ K
    · obtain ⟨U, _, hxU, F, _, hZero, hFlow⟩ := hCharts x hx
      exact ⟨fun t => F (x, t), hZero x hxU, hFlow x hxU⟩
    · exact ⟨fun _ => x, rfl, (isMIntegralCurve_const (I := Model E) (hOff x hx)).isMIntegralCurveOn _⟩
  choose γ hZero hFlow using fun x => exists_isMIntegralCurve_of_isMIntegralCurveOn hW₁ hε hShort x
  let Φ (q : M × ℝ) := γ q.1 q.2
  have hConst (x : M) (hx : x ∉ K) : γ x = fun _ => x :=
    isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hW₁ (hFlow x) (isMIntegralCurve_const (hOff x hx)) (hZero x)
  have hAdd (x : M) (s t : ℝ) : Φ (x, s + t) = Φ (Φ (x, s), t) := by
    have hStart : (γ x ∘ (· + s)) 0 = γ (Φ (x, s)) 0 := by
      rw [hZero, Function.comp_apply, zero_add]
    have hEq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless hW₁ ((hFlow x).comp_add s)
      (hFlow (Φ (x, s))) hStart
    exact (congrArg (γ x) (add_comm s t)).trans (congrFun hEq t)
  have hSmall (q : M × ℝ) (hq : q.2 ∈ Ioo (-ε) ε) :
      ContMDiffAt (FlowModel E) (Model E) ∞ Φ q := by
    by_cases hp : q.1 ∈ K
    · obtain ⟨U, hU, hPU, F, hSm, hF₀, hF⟩ := hCharts q.1 hp
      have hEq (y : M) (hy : y ∈ U) : EqOn (fun t => F (y, t)) (γ y) (Ioo (-ε) ε) :=
        isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ⟨neg_lt_zero.mpr hε, hε⟩ hW₁
          (hF y hy) ((hFlow y).isMIntegralCurveOn _) ((hF₀ y hy).trans (hZero y).symm)
      apply (hSm q ⟨hPU, hq⟩).congr_of_eventuallyEq
      filter_upwards [continuousAt_fst.eventually (hU.eventually_mem hPU),
        continuousAt_snd.eventually (isOpen_Ioo.eventually_mem hq)] with z hz ht
      exact (hEq z.1 hz ht).symm
    · apply contMDiffAt_fst.congr_of_eventuallyEq
      filter_upwards [continuousAt_fst.eventually (hK.isClosed.isOpen_compl.eventually_mem hp)] with z hz
      exact congrArg (fun ζ : ℝ → M => ζ z.2) (hConst z.1 hz)
  have hTime (t : ℝ) : ContMDiff (Model E) (Model E) ∞ (fun x => Φ (x, t)) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (|t| / ε)
    have hn₀ : 0 < (n : ℝ) := (div_nonneg (abs_nonneg t) hε.le).trans_lt hn
    let τ := t / n
    have hτ : τ ∈ Ioo (-ε) ε := by
      apply abs_lt.mp
      dsimp [τ]
      rw [abs_div, abs_of_pos hn₀]
      exact (div_lt_iff₀ hn₀).mpr (by simpa only [mul_comm] using (div_lt_iff₀ hε).mp hn)
    have hτSm : ContMDiff (Model E) (Model E) ∞ (fun x => Φ (x, τ)) := fun x =>
      (hSmall (x, τ) hτ).comp x (contMDiffAt_id.prodMk contMDiffAt_const)
    have hIter (k : ℕ) : ContMDiff (Model E) (Model E) ∞ (fun x => Φ (x, k * τ)) := by
      induction k with
      | zero =>
        have hEq : (fun x => Φ (x, (0 : ℕ) * τ)) = id := by funext x; simp [Φ, hZero]
        rw [hEq]
        exact contMDiff_id
      | succ k hk =>
        have hEq : (fun x => Φ (x, (k + 1 : ℕ) * τ)) = (fun x => Φ (x, τ)) ∘ (fun x => Φ (x, k * τ)) := by
          funext x
          simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Function.comp_apply, hAdd]
        rw [hEq]
        exact hτSm.comp hk
    have ht : (n : ℝ) * τ = t := by dsimp [τ]; field_simp
    simpa only [ht] using hIter n
  refine ⟨Φ, ?_, hZero, hFlow, hAdd⟩
  intro q
  let F (z : M × ℝ) := (Φ (z.1, q.2), z.2 - q.2)
  have hF : ContMDiffAt (FlowModel E) (FlowModel E) ∞ F q :=
    (((hTime q.2) q.1).comp q contMDiffAt_fst).prodMk
      (contMDiffAt_snd.sub contMDiffAt_const)
  have hQ : (F q).2 ∈ Ioo (-ε) ε := by
    change q.2 - q.2 ∈ Ioo (-ε) ε
    rw [sub_self]
    exact ⟨neg_lt_zero.mpr hε, hε⟩
  have hEq : Φ ∘ F = Φ := by
    funext z
    change Φ (Φ (z.1, q.2), z.2 - q.2) = Φ z
    rw [← hAdd, show q.2 + (z.2 - q.2) = z.2 by abel]
  rw [← hEq]
  exact (hSmall (F q) hQ).comp q hF

end

end Uniruledness.AbelianCover
