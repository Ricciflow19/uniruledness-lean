import Uniruledness.AbelianCover.QuadraticMorseSurgery
import Uniruledness.AbelianCover.RadialNormClamp
import Mathlib.Topology.Homotopy.Basic

/-! The local negative disk of a Morse chart is the extra core
left by pushing positive directions toward the lower sublevel. -/

namespace Uniruledness.AbelianCover

open Set
open scoped unitInterval

noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The local lower sublevel together with the portion of the
negative axis between that sublevel and the critical point. -/
def quadraticMorseLowerCore (a : ℝ) : Set (E × V) :=
  {z | quadraticMorseFunction z ≤ -a} ∪ {z | ‖z.1‖ ^ 2 ≤ a ∧ z.2 = 0}

set_option maxHeartbeats 4500000 in
/-- Shortening the positive directions retracts the quadratic
chart onto its lower sublevel together with the negative disk.
All intermediate moves keep the negative coordinate and never
increase the positive radius. -/
theorem exists_quadraticMorseLowerCore_homotopy (a : ℝ) :
    ∃ H : C(I × (E × V), E × V),
      (∀ z, H (0, z) = z) ∧ (∀ z, H (1, z) ∈ quadraticMorseLowerCore a) ∧
      (∀ t z, z ∈ quadraticMorseLowerCore a → H (t, z) = z) ∧
      (∀ t z, (H (t, z)).1 = z.1) ∧
      ∀ t z, ‖(H (t, z)).2‖ ≤ ‖z.2‖ := by
  let ρ (u : E) := Real.sqrt (‖u‖ ^ 2 - a)
  let w (z : E × V) := radialNormClamp (ρ z.1) z.2
  let H₀ (q : I × (E × V)) :=
    (q.2.1, (1 - q.1.val) • q.2.2 + q.1.val • w q.2)
  have hρ : Continuous ρ := Real.continuous_sqrt.comp ((continuous_norm.pow 2).sub continuous_const)
  have hw : Continuous w := continuous_radialNormClamp.comp ((hρ.comp continuous_fst).prodMk continuous_snd)
  have hH : Continuous H₀ := by
    unfold H₀
    fun_prop
  have hwN (z : E × V) : ‖w z‖ = min ‖z.2‖ (ρ z.1) := by
    change ‖radialNormClamp (ρ z.1) z.2‖ = _
    rw [norm_radialNormClamp, max_eq_left (Real.sqrt_nonneg _)]
  have hAt₁ (z : E × V) : H₀ (1, z) = (z.1, w z) := by simp [H₀]
  refine ⟨⟨H₀, hH⟩, fun z => ?_, ?_, ?_, fun _ _ => rfl, ?_⟩
  · change H₀ (0, z) = z
    simp [H₀]
  · intro z
    change H₀ (1, z) ∈ quadraticMorseLowerCore a
    rw [hAt₁]
    by_cases hz : a ≤ ‖z.1‖ ^ 2
    · left
      change ‖w z‖ ^ 2 - ‖z.1‖ ^ 2 ≤ -a
      have he : ‖w z‖ ≤ ρ z.1 := (hwN z).le.trans (min_le_right _ _)
      have hSq := pow_le_pow_left₀ (norm_nonneg _) he 2
      rw [show ρ z.1 ^ 2 = ‖z.1‖ ^ 2 - a from Real.sq_sqrt (sub_nonneg.mpr hz)] at hSq
      linarith
    · right
      have hle : ‖z.1‖ ^ 2 ≤ a := le_of_lt (lt_of_not_ge hz)
      refine ⟨hle, norm_eq_zero.mp ?_⟩
      rw [hwN, show ρ z.1 = 0 from Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hle),
        min_eq_right (norm_nonneg _)]
  · intro t z hz
    have he : w z = z.2 := by
      rcases hz with hl | hd
      · apply radialNormClamp_eq_self
        apply Real.le_sqrt_of_sq_le
        change ‖z.2‖ ^ 2 - ‖z.1‖ ^ 2 ≤ -a at hl
        linarith
      · have hZ : z.2 = 0 := hd.2
        simp [w, radialNormClamp, hZ]
    change H₀ (t, z) = z
    rw [show H₀ (t, z) = (z.1, (1 - t.val) • z.2 + t.val • z.2) by simp only [H₀, he],
      ← add_smul, sub_add_cancel, one_smul, Prod.mk.eta]
  · intro t z
    have h₀ : 0 ≤ t.val := t.property.1
    have h₁ : 0 ≤ 1 - t.val := sub_nonneg.mpr t.property.2
    change ‖(1 - t.val) • z.2 + t.val • w z‖ ≤ ‖z.2‖
    calc
      _ ≤ (1 - t.val) * ‖z.2‖ + t.val * ‖w z‖ := by
        simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg h₀, abs_of_nonneg h₁] using
          norm_add_le ((1 - t.val) • z.2) (t.val • w z)
      _ ≤ (1 - t.val) * ‖z.2‖ + t.val * ‖z.2‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ((hwN z).le.trans (min_le_left _ _)) h₀)
      _ = ‖z.2‖ := by ring

end

end Uniruledness.AbelianCover
