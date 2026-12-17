import Uniruledness.AbelianCover.CompactManifoldTwoPointIsotopy
import Uniruledness.AbelianCover.MorseLevelIsotopyRealization

/-! Independently redirect the backward continuations
from two points of a regular level by changing the
gradient field only in a lower strip. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 11500000 in
/-- If points with prescribed backward avoidance are dense
on a regular reference level, the gradient can be changed
in the lower strip to enforce avoidance at two distinct
reference points while preserving the height slope and
all reference-level forward limits. -/
theorem exists_gradientFlow_avoiding_limits_at_two_reference_points
    (f : M → ℝ) (hf : ContMDiff (Model I) R ∞ f)
    (W : ∀ x : M, TangentSpace (Model I) x)
    (hW : ContMDiff (Model I) ((Model I).prod (Model I)) ∞
      (fun x => TotalSpace.mk' (I → ℝ) x (W x)))
    {K₀ : Set M} (hK₀ : IsCompact K₀) (hOff : ∀ x ∉ K₀, W x = 0)
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model I).prod R) (Model I) ∞ Φ)
    (hZero : ∀ x, Φ (x, 0) = x)
    (hFlow : ∀ x, IsMIntegralCurve (I := Model I) (fun t => Φ (x, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model I) R f x (W x))
    {l u a₀ a₁ a₂ b : ℝ} (hl : l < a₀) (ha₀ : a₀ < a₁) (ha₁ : a₁ < a₂)
    (ha₂ : a₂ < b) (hb : b < u)
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hPos : ∀ x, f x ∈ Icc l u → (0 : ℝ) < mfderiv (Model I) R f x (W x))
    {d : ℕ} (A : RegularLevelAtlas (I := I) f b d)
    (x y : {z : M // f z = b}) (hxy : x ≠ y) (P : Set M)
    (hDense : ∀ U : Set {z : M // f z = b}, IsOpen U → U.Nonempty →
      ∃ w ∈ U, ∀ p ∈ P, ¬ Tendsto (fun t => Φ (w.val, t)) atBot (𝓝 p)) :
    ∃ (V : ∀ x : M, TangentSpace (Model I) x) (Ψ : M × ℝ → M),
      ContMDiff (Model I) ((Model I).prod (Model I)) ∞
        (fun x => TotalSpace.mk' (I → ℝ) x (V x)) ∧
      ContMDiff ((Model I).prod R) (Model I) ∞ Ψ ∧
      (∀ z, Ψ (z, 0) = z) ∧ (∀ z, IsMIntegralCurve (I := Model I) (fun t => Ψ (z, t)) V) ∧
      (∀ z s t, Ψ (z, s + t) = Ψ (Ψ (z, s), t)) ∧
      (∀ z, mfderiv (Model I) R f z (V z) = mfderiv (Model I) R f z (W z)) ∧
      (∀ z, f z ∉ Icc a₁ a₂ → V z = W z) ∧
      (∀ (z : {w : M // f w = b}) q, Tendsto (fun t => Ψ (z.val, t)) atTop (𝓝 q) ↔
        Tendsto (fun t => Φ (z.val, t)) atTop (𝓝 q)) ∧
      ∀ p ∈ P, ¬ Tendsto (fun t => Ψ (x.val, t)) atBot (𝓝 p) ∧
        ¬ Tendsto (fun t => Ψ (y.val, t)) atBot (𝓝 p) := by
  let N := {z : M // f z = b}
  let := A.chartedSpace
  let := A.isManifold
  let : Nonempty N := ⟨x⟩
  have hLevel : IsCompact {z : M | f z = b} :=
    hK.of_isClosed_subset (isClosed_eq hf.continuous continuous_const)
      (fun z hz => by
        change f z ∈ Icc l u
        rw [show f z = b from hz]
        exact ⟨(hl.trans (ha₀.trans (ha₁.trans ha₂))).le, hb.le⟩)
  let : CompactSpace N := isCompact_iff_compactSpace.mp hLevel
  obtain ⟨U, V, hU, hV, hxU, hyV, hMove⟩ :=
    exists_smooth_isotopy_moving_two_nearby_points (F := Fin d → ℝ) x y hxy
  obtain ⟨x', hx', hxAvoid⟩ := hDense U hU ⟨x, hxU⟩
  obtain ⟨y', hy', hyAvoid⟩ := hDense V hV ⟨y, hyV⟩
  obtain ⟨S, hSrc, hTgt, hSm, hSi, hTime, hS₀, hX, hY⟩ := hMove x' hx' y' hy'
  have hSrc' (z : N) (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) : (z, t) ∈ S.source :=
    hSrc.symm ▸ ⟨mem_univ _, ht⟩
  have hOne : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  have hSinv (z : N) (w : N) (h : (S (z, 1)).1 = w) : (S.symm (w, 1)).1 = z := by
    have he : S (z, 1) = (w, 1) := Prod.ext h (hTime _ (hSrc' z 1 hOne))
    exact congrArg (Prod.fst : N × ℝ → N) (he ▸ S.left_inv (hSrc' z 1 hOne))
  have hInv₀ (z : N) : S.symm (z, 0) = (z, 0) := by
    have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
    have he := S.left_inv (hSrc' z 0 h0)
    rwa [hS₀] at he
  obtain ⟨W', Ψ, hW', hΨ, hΨ₀, hΨFlow, hΨAdd, hSlope, hEq, hBack, hForw⟩ :=
    exists_gradientFlow_realizing_level_isotopy f hf W hW hK₀ hOff Φ hΦ hZero hFlow hAdd hNonneg
      hl ha₀ ha₁ ha₂ hb hK hPos A S.symm (hTgt.trans hSrc) hTgt.symm
      hSi hSm (fun z hz => parameter_eq_symm_of_preserved S hTime hz) hInv₀
  refine ⟨W', Ψ, hW', hΨ, hΨ₀, hΨFlow, hΨAdd, hSlope, hEq, hForw, ?_⟩
  intro p hp
  have hxB := hBack x' p
  have hyB := hBack y' p
  rw [hSinv x x' hX] at hxB
  rw [hSinv y y' hY] at hyB
  exact ⟨fun h => hxAvoid p hp (hxB.mp h), fun h => hyAvoid p hp (hyB.mp h)⟩

end

end Uniruledness.AbelianCover
