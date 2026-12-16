import Uniruledness.AbelianCover.MorseTraceCapCollar
import Uniruledness.AbelianCover.SmoothOpenSubsetTransition

/-! The product collar and the quadratic handle collar are the
source and target of one smooth ambient transition. -/

namespace Uniruledness.AbelianCover

open Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev Sphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (finrank ℝ V = n + 1)]

set_option maxHeartbeats 5700000 in
omit [FiniteDimensional ℝ V] in
/-- The handle collar transition on the whole open strip, with its
source, target, height and squared radius specified. -/
theorem exists_morseTraceCapTransition {m : ℕ} [Fact (finrank ℝ E = m + 1)]
    (p₀ : Sphere E) (q₀ : Sphere V) {τ l u a b : ℝ}
    (hτ : 0 < τ) (hlu : l < u) (ha : 0 < a) (hab : a < b) (hl : -(τ + 2 * a ^ 2) ≤ l) (hu : u ≤ τ + 2 * a ^ 2) :
    ∃ e : PartialDiffeomorph ((J ℝ).prod ((J E).prod (𝓡 n))) (J (E × V))
      (ℝ × (E × Sphere V)) (E × V) ∞,
      e.source = morseTraceCapCollarRegion (E := E) (V := V) l u a b ∧
      e.target = morseTraceAngularRegion (E := E) (V := V) l u (τ + 2 * a ^ 2) (τ + 2 * b ^ 2) ∧
      ∀ x ∈ e.source, quadraticMorseFunction (e x) = x.1 ∧
        quadraticMorseSquaredRadius (e x) = τ + 2 * ‖x.2.1‖ ^ 2 ∧
        (x.1 = τ → e x = (positiveQuadraticMorseLevel τ hτ x.2).val) ∧
        (x.1 = -τ → e x = (negativeQuadraticMorseLevel τ hτ
          (((logarithmicPolarHomeomorph p₀).symm x.2.1).2, ‖x.2.1‖ • x.2.2.val)).val) := by
  let S := morseTraceCapCollarRegion (E := E) (V := V) l u a b
  let T := morseTraceAngularRegion (E := E) (V := V) l u (τ + 2 * a ^ 2) (τ + 2 * b ^ 2)
  let D := morseTraceHandleCollarDiffeomorph (V := V) (m := m) (n := n) p₀ ha hab hl hu
  obtain ⟨h, hh⟩ := nonempty_Ioo.mpr hlu
  obtain ⟨r, hr⟩ := nonempty_Ioo.mpr hab
  have hNorm : ‖r • p₀.val‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans hr.1), mem_sphere_zero_iff_norm.mp p₀.property, mul_one]
  let x₀ : S := ⟨(h, r • p₀.val, q₀), hh, show ‖r • p₀.val‖ ∈ Ioo a b from hNorm.symm ▸ hr⟩
  obtain ⟨e, heS, heT, heApp⟩ := exists_partialDiffeomorph_of_opens_diffeomorph S T ⟨x₀⟩ ⟨D x₀⟩ D
  exact ⟨e, heS, heT, fun x hx => by
    have hx' : x ∈ (S : Set (ℝ × (E × Sphere V))) := heS ▸ hx
    let z : S := ⟨x, hx'⟩
    have h := morseTraceHandleCollarDiffeomorph_height_radius (m := m) (n := n) p₀ ha hab hl hu z
    have hEnd := morseTraceHandleCollarDiffeomorph_at_levels (m := m) (n := n)
      p₀ hτ ha hab hl hu z
    exact (heApp z).symm ▸ And.intro h.1 (And.intro h.2 hEnd)⟩

end

end Uniruledness.AbelianCover
