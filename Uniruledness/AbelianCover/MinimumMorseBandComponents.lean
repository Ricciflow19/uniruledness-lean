import Uniruledness.AbelianCover.MorseMinimumBackwardBasin
import Uniruledness.AbelianCover.BackwardEscapeFromMorseCriticalSheets

/-! In a band containing only Morse minima, backward
trajectories partition the band into the part coming
from the lower boundary and the individual minimum
basins. These parts are open and closed. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

/-- The backward-flow part of a band associated with a
critical point, or with passage below the lower height. -/
def backwardMorseBandPart (f : M → ℝ) (Φ : M × ℝ → M) (a b : ℝ) :
    Option M → Set ↥(f ⁻¹' Icc a b)
  | none => {x | ∃ t ≤ 0, f (Φ (x.val, t)) < a}
  | some p => {x | Tendsto (fun t => Φ (x.val, t)) atBot (𝓝 p)}

set_option maxHeartbeats 8700000 in
/-- If every critical point of a compact Morse band has
an open backward basin, these basins and the backward
escape region partition the band into clopen sets. -/
theorem backward_morse_band_partition_by_open_basins
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f)
    (W : ∀ x : M, TangentSpace (Model D) x)
    (Φ : M × ℝ → M) (hΦ : Continuous Φ)
    (hZero : ∀ x, Φ (x, 0) = x) (hFlow : ∀ x, IsMIntegralCurve (I := Model D) (fun t => Φ (x, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model D) R f x (W x))
    {a b : ℝ} (hK : IsCompact (f ⁻¹' Icc a b))
    (hDistinct : InjOn f {x | mfderiv (Model D) R f x = 0})
    (hPos : ∀ x, f x ∈ Icc a b → mfderiv (Model D) R f x ≠ 0 →
      (0 : ℝ) < mfderiv (Model D) R f x (W x))
    (hOpen : ∀ p, f p ∈ Icc a b → mfderiv (Model D) R f p = 0 →
      IsOpen {x | Tendsto (fun t => Φ (x, t)) atBot (𝓝 p)}) :
    let P := {p : M // f p ∈ Icc a b ∧ mfderiv (Model D) R f p = 0}
    let S (k : Option P) := backwardMorseBandPart f Φ a b (k.map Subtype.val)
    (∀ k, IsClopen (S k)) ∧ ∀ x : ↥(f ⁻¹' Icc a b), ∃! k, x ∈ S k := by
  classical
  let K := f ⁻¹' Icc a b
  let P := {p : M // f p ∈ Icc a b ∧ mfderiv (Model D) R f p = 0}
  let S (k : Option P) := backwardMorseBandPart f Φ a b (k.map Subtype.val)
  have hS : ∀ k, IsOpen (S k) := by
    intro k
    cases k with
    | none =>
      have hEq : S none = ⋃ t : Iic (0 : ℝ), {x : K | f (Φ (x.val, t.val)) < a} := by
        ext x
        constructor
        · rintro ⟨t, ht, h⟩
          exact mem_iUnion.mpr ⟨⟨t, ht⟩, h⟩
        · intro hx
          obtain ⟨t, ht⟩ := mem_iUnion.mp hx
          exact ⟨t.val, t.property, ht⟩
      rw [hEq]
      exact isOpen_iUnion fun t => isOpen_lt
        (hf.continuous.comp (hΦ.comp (continuous_subtype_val.prodMk continuous_const))) continuous_const
    | some p => exact (hOpen p.val p.property.1 p.property.2).preimage continuous_subtype_val
  have hCover (x : K) : ∃ k, x ∈ S k := by
    have hx : f x.val ∈ Icc a b := x.property
    have hIncl : f ⁻¹' Icc a (f x.val) ⊆ K := preimage_mono (Icc_subset_Icc_right hx.2)
    have hK' := hK.of_isClosed_subset (isClosed_Icc.preimage hf.continuous) hIncl
    rcases gradient_orbit_descends_past_or_converges_to_critical_point f hf W Φ hΦ hZero hFlow hAdd
        hNonneg hK' hDistinct (fun y hy => hPos y (hIncl hy)) with h | ⟨p, hp, hCrit, hLim⟩
    · exact ⟨none, h⟩
    · exact ⟨some ⟨p, hIncl hp, hCrit⟩, hLim⟩
  have hLimitHeight (x : K) (p : P) (h : x ∈ S (some p)) (t : ℝ) :
      f p.val ≤ f (Φ (x.val, t)) :=
    le_of_tendsto ((hf.continuous.tendsto p.val).comp h)
      ((eventually_le_atBot t).mono (fun s hs =>
        monotone_height_of_gradientLikeFlow f (hf.mdifferentiable (by simp)) W Φ hFlow hNonneg x.val hs))
  have hUnique (x : K) (k j : Option P) (hk : x ∈ S k) (hj : x ∈ S j) : k = j := by
    cases k with
    | none =>
      cases j with
      | none => rfl
      | some p =>
        obtain ⟨t, _, ht⟩ := hk
        exact (ht.not_ge (p.property.1.1.trans (hLimitHeight x p hj t))).elim
    | some p =>
      cases j with
      | none =>
        obtain ⟨t, _, ht⟩ := hj
        exact (ht.not_ge (p.property.1.1.trans (hLimitHeight x p hk t))).elim
      | some q =>
        exact congrArg some (Subtype.ext (tendsto_nhds_unique hk hj))
  refine ⟨?_, fun x => ?_⟩
  · intro k
    refine ⟨isOpen_compl_iff.mp ?_, hS k⟩
    have hEq : (S k)ᶜ = ⋃ j : {j : Option P // j ≠ k}, S j.val := by
      ext x
      constructor
      · intro hx
        obtain ⟨j, hj⟩ := hCover x
        exact mem_iUnion.mpr ⟨⟨j, fun he => hx (he ▸ hj)⟩, hj⟩
      · intro hx
        obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact fun hk => j.property (hUnique x j.val k hj hk)
    rw [hEq]
    exact isOpen_iUnion (fun j => hS j.val)
  · obtain ⟨k, hk⟩ := hCover x
    exact ⟨k, hk, fun j hj => hUnique x j k hj hk⟩

end

end Uniruledness.AbelianCover
