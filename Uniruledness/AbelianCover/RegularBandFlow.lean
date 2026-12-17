import Uniruledness.AbelianCover.CompactUnitHeightVectorField
import Uniruledness.AbelianCover.RegularHeightFlow
import Uniruledness.AbelianCover.SmoothCompactSupportFlow
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Diffeomorph

/-! A compact regular band has equivariant level identifications by the height flow. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

/-- A real curve follows the affine path when it has unit derivative
near each coincidence with that path on the interval. -/
theorem eqOn_affine_of_locally_unit_derivative_at_coincidence (g : ℝ → ℝ) (hg : Continuous g)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hDer : ∀ t ∈ Icc a b, g t = g t₀ + (t - t₀) → ∀ᶠ s in 𝓝 t, HasDerivAt g 1 s) :
    ∀ t ∈ Icc a b, g t = g t₀ + (t - t₀) := by
  let G (t : ℝ) := g t₀ + (t - t₀)
  let S := {t | g t = G t}
  have hG (t : ℝ) : HasDerivAt G 1 t := ((hasDerivAt_id t).sub_const t₀).const_add (g t₀)
  have hS : IsClosed S := isClosed_eq hg (continuous_const.add (continuous_id.sub continuous_const))
  have hInt (t : ℝ) (ht : t ∈ Icc a b) (h : t ∈ S) : t ∈ interior S := by
    obtain ⟨r, hr, hrSub⟩ := Metric.mem_nhds_iff.mp (hDer t ht h)
    have hEq : EqOn g G (Metric.ball t r) :=
      isOpen_ball.eqOn_of_deriv_eq isPreconnected_ball
        (fun s hs => (hrSub hs).differentiableAt.differentiableWithinAt)
        (fun s _ => (hG s).differentiableAt.differentiableWithinAt)
        (fun s hs => (hrSub hs).deriv.trans (hG s).deriv.symm) (mem_ball_self hr) h
    exact mem_interior_iff_mem_nhds.mpr ((isOpen_ball.eventually_mem (mem_ball_self hr)).mono hEq)
  have hCover : Icc a b ⊆ interior S ∪ Sᶜ := by
    intro t ht
    by_cases h : t ∈ S
    · exact Or.inl (hInt t ht h)
    · exact Or.inr h
  have hStart : t₀ ∈ S := by simp [S, G]
  have hSub := (convex_Icc a b).isPreconnected.subset_left_of_subset_union
    isOpen_interior hS.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
    hCover ⟨t₀, ht₀, hInt t₀ ht₀ hStart⟩
  exact fun t ht => interior_subset (hSub ht)

/-- If a real curve has unit derivative inside an open band, it
follows the predicted affine path on every interval for which that
path stays strictly inside the band. -/
theorem eqOn_affine_of_unit_derivative_in_band (g : ℝ → ℝ) (hg : Continuous g)
    {a b t₀ l u : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hSafe : ∀ t ∈ Icc a b, g t₀ + (t - t₀) ∈ Ioo l u)
    (hDer : ∀ t, g t ∈ Ioo l u → HasDerivAt g 1 t) :
    ∀ t ∈ Icc a b, g t = g t₀ + (t - t₀) := by
  refine eqOn_affine_of_locally_unit_derivative_at_coincidence g hg ht₀ fun t ht he => ?_
  have hIn : g t ∈ Ioo l u := he.symm ▸ hSafe t ht
  filter_upwards [hg.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hIn)] with s hs
  exact hDer s hs

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Along an integral curve, the derivative of a height function
is the height differential applied to the generating field. -/
theorem hasDerivAt_height_along_integralCurve (f : M → ℝ)
    (hf : MDifferentiable (Model E) (Model ℝ) f)
    (W : ∀ x : M, TangentSpace (Model E) x) {γ : ℝ → M}
    (hγ : IsMIntegralCurve (I := Model E) γ W) (t : ℝ) :
    HasDerivAt (f ∘ γ) (mfderiv (Model E) (Model ℝ) f (γ t) (W (γ t))) t := by
  let D : TangentSpace (Model E) (γ t) →L[ℝ] ℝ := mfderiv (Model E) (Model ℝ) f (γ t)
  have h := HasMFDerivAt.comp t (hf (γ t)).hasMFDerivAt (hγ t)
  have hF : HasFDerivAt (f ∘ γ) (D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (W (γ t)))) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp h
  have h1 : (1 : ℝ →L[ℝ] ℝ).smulRight (W (γ t)) 1 = W (γ t) := by
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
  have h' := hF.hasDerivAt
  change HasDerivAt (f ∘ γ) (D ((1 : ℝ →L[ℝ] ℝ).smulRight (W (γ t)) 1)) t at h'
  rwa [h1] at h'

set_option maxHeartbeats 2500000 in
/-- The unit-height flow realizes a prescribed change of
height whenever both heights lie in the regular band. -/
theorem regularBandFlow_height_eq (f : M → ℝ)
    (hf : ContMDiff (Model E) (Model ℝ) ∞ f)
    (W : ∀ x : M, TangentSpace (Model E) x) (Φ : M × ℝ → M)
    (hΦ : ContMDiff ((Model E).prod (Model ℝ)) (Model E) ∞ Φ)
    (hZero : ∀ p, Φ (p, 0) = p)
    (hFlow : ∀ p, IsMIntegralCurve (I := Model E) (fun t => Φ (p, t)) W)
    {l u : ℝ}
    (hW : ∀ p, f p ∈ Ioo l u → mfderiv (Model E) (Model ℝ) f p (W p) = (1 : ℝ))
    (x : M) {c d : ℝ} (hc : c ∈ Ioo l u) (hd : d ∈ Ioo l u) (hx : f x = c) :
    f (Φ (x, d - c)) = d := by
  let g (t : ℝ) := f (Φ (x, t))
  have hg : Continuous g := hf.continuous.comp (hΦ.continuous.comp (continuous_const.prodMk continuous_id))
  have hG₀ : g 0 = c := (congrArg f (hZero x)).trans hx
  have h₀ : (0 : ℝ) ∈ uIcc 0 (d - c) := left_mem_uIcc
  have hEnd : d - c ∈ uIcc (0 : ℝ) (d - c) := right_mem_uIcc
  have hSafe (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) (d - c)) : g 0 + (t - 0) ∈ Ioo l u := by
    rw [hG₀, sub_zero]
    rcases le_total c d with hcd | hdc
    · rw [uIcc_of_le (sub_nonneg.mpr hcd)] at ht
      exact ⟨by linarith [hc.1, ht.1], by linarith [hd.2, ht.2]⟩
    · rw [uIcc_of_ge (sub_nonpos.mpr hdc)] at ht
      exact ⟨by linarith [hd.1, ht.1], by linarith [hc.2, ht.2]⟩
  have hDer (t : ℝ) (ht : g t ∈ Ioo l u) : HasDerivAt g 1 t :=
    (hW _ ht) ▸ hasDerivAt_height_along_integralCurve f (hf.mdifferentiable (by simp)) W (hFlow x) t
  have h := eqOn_affine_of_unit_derivative_in_band g hg h₀ hSafe hDer _ hEnd
  change g (d - c) = d
  rw [h, hG₀]
  ring

set_option maxHeartbeats 2500000 in
/-- The time difference between two levels in a regular open band
is exactly the time needed by the unit-height flow to identify them. -/
def regularBandLevelHomeomorph (f : M → ℝ)
    (hf : ContMDiff (Model E) (Model ℝ) ∞ f)
    (W : ∀ x : M, TangentSpace (Model E) x) (Φ : M × ℝ → M)
    (hΦ : ContMDiff ((Model E).prod (Model ℝ)) (Model E) ∞ Φ)
    (hZero : ∀ p, Φ (p, 0) = p)
    (hFlow : ∀ p, IsMIntegralCurve (I := Model E) (fun t => Φ (p, t)) W)
    (hAdd : ∀ p s t, Φ (p, s + t) = Φ (Φ (p, s), t))
    {l u a b : ℝ} (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u)
    (hW : ∀ p, f p ∈ Ioo l u → mfderiv (Model E) (Model ℝ) f p (W p) = (1 : ℝ)) :
    {p : M // f p = a} ≃ₜ {p : M // f p = b} := by
  let hMap := regularBandFlow_height_eq f hf W Φ hΦ hZero hFlow hW
  exact {
    toFun := fun x => ⟨Φ (x.1, b - a), hMap x.1 ha hb x.2⟩
    invFun := fun y => ⟨Φ (y.1, a - b), hMap y.1 hb ha y.2⟩
    left_inv := fun x => Subtype.ext (by
      change Φ (Φ (x.1, b - a), a - b) = x.1
      rw [← hAdd, show b - a + (a - b) = 0 by ring, hZero])
    right_inv := fun y => Subtype.ext (by
      change Φ (Φ (y.1, a - b), b - a) = y.1
      rw [← hAdd, show a - b + (b - a) = 0 by ring, hZero])
    continuous_toFun := (hΦ.continuous.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
    continuous_invFun := (hΦ.continuous.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _ }

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

set_option maxHeartbeats 3200000 in
/-- Across a compact band with no critical points, a smooth ambient
diffeomorphism carries the first regular level onto the second. -/
theorem exists_compactRegularBand_ambientDiffeomorph (f : M → ℝ)
    (hf : ContMDiff (Model E) (Model ℝ) ∞ f)
    {l u a b : ℝ} (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u)
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → mfderiv (Model E) (Model ℝ) f x ≠ 0) :
    ∃ D : M ≃ₘ^∞⟮Model E, Model E⟯ M, ∀ x, f x = a ↔ f (D x) = b := by
  obtain ⟨C, W, hC, hOff, hSmooth, hUnit, _⟩ :=
    exists_compactlySupported_unitHeightVectorField_matching f hf (K := f ⁻¹' Icc l u)
      (A := ∅) (U := ∅) hK isClosed_empty (empty_subset _) isOpen_empty (empty_subset _)
      hRegular (fun _ => 0) contMDiffOn_empty (by simp)
  obtain ⟨Φ, hΦ, hZero, hFlow, hAdd⟩ := exists_smooth_manifoldFlow_of_compact_support W hSmooth hC hOff
  have hW (p : M) (hp : f p ∈ Ioo l u) : mfderiv (Model E) (Model ℝ) f p (W p) = (1 : ℝ) :=
    hUnit p (Ioo_subset_Icc_self hp)
  let H := regularBandLevelHomeomorph f hf W Φ hΦ hZero hFlow hAdd ha hb hW
  let D : M ≃ₘ^∞⟮Model E, Model E⟯ M :=
    { toFun := fun x => Φ (x, b - a)
      invFun := fun y => Φ (y, a - b)
      left_inv := fun x => by
        change Φ (Φ (x, b - a), a - b) = x
        rw [← hAdd, show b - a + (a - b) = 0 by ring, hZero]
      right_inv := fun y => by
        change Φ (Φ (y, a - b), b - a) = y
        rw [← hAdd, show a - b + (b - a) = 0 by ring, hZero]
      contMDiff_toFun := hΦ.comp (contMDiff_id.prodMk contMDiff_const)
      contMDiff_invFun := hΦ.comp (contMDiff_id.prodMk contMDiff_const) }
  refine ⟨D, fun x => ⟨fun hx => (H ⟨x, hx⟩).2, ?_⟩⟩
  intro hx
  have h := (H.symm ⟨D x, hx⟩).2
  change f (D.symm (D x)) = a at h
  exact (congrArg f (D.left_inv x)).symm.trans h

end

end Uniruledness.AbelianCover
