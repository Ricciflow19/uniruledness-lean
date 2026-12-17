import Uniruledness.AbelianCover.RegularBandFlow
import Mathlib.Topology.Homotopy.Basic

/-! Flow down a compact regular band to retract an upper
sublevel to the lower sublevel, keeping the latter fixed. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

set_option maxHeartbeats 5600000 in
/-- With no critical points in the compact band, truncate the
negative flow time at the lower sublevel. This is a strong
deformation retraction of the upper sublevel. -/
theorem exists_compactRegularBand_sublevel_deformation_retraction
    (f : M → ℝ) (hf : ContMDiff (Model E) (Model ℝ) ∞ f)
    {l u a b : ℝ} (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u) (hab : a ≤ b)
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → mfderiv (Model E) (Model ℝ) f x ≠ 0) :
    let L := f ⁻¹' Iic a
    let U := f ⁻¹' Iic b
    let j : C(L, U) := ⟨fun x => ⟨x.val, x.property.trans hab⟩, continuous_subtype_val.subtype_mk _⟩
    ∃ r : C(U, L), (ContinuousMap.id U).HomotopicRel (j.comp r) (Subtype.val ⁻¹' L) := by
  let L := f ⁻¹' Iic a
  let U := f ⁻¹' Iic b
  obtain ⟨K', W, hK', hOff, hSmooth, hUnit, _⟩ :=
    exists_compactlySupported_unitHeightVectorField_matching f hf (K := f ⁻¹' Icc l u)
      (A := ∅) (U := ∅) hK isClosed_empty (empty_subset _) isOpen_empty (empty_subset _)
      hRegular (fun _ => 0) contMDiffOn_empty (by simp)
  obtain ⟨Φ, hΦ, hZero, hFlow, _⟩ := exists_smooth_manifoldFlow_of_compact_support W hSmooth hK' hOff
  have hW (p : M) (hp : f p ∈ Ioo l u) : mfderiv (Model E) (Model ℝ) f p (W p) = (1 : ℝ) :=
    hUnit p (Ioo_subset_Icc_self hp)
  let s (q : I × U) := q.1.val * min 0 (a - f q.2.val)
  let G (q : I × U) := Φ (q.2.val, s q)
  have hf' : Continuous (fun q : I × U => f q.2.val) :=
    hf.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hMin : Continuous (fun q : I × U => min (0 : ℝ) (a - f q.2.val)) :=
    Continuous.min (continuous_const (y := (0 : ℝ))) (continuous_const.sub hf')
  have hs : Continuous s := (continuous_subtype_val.comp continuous_fst).mul hMin
  have hG : Continuous G :=
    hΦ.continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk hs)
  have hFix (t : I) (x : U) (hx : x.val ∈ L) : G (t, x) = x.val := by
    have hx' : 0 ≤ a - f x.val := sub_nonneg.mpr hx
    change Φ (x.val, t.val * min 0 (a - f x.val)) = x.val
    rw [min_eq_left hx', mul_zero, hZero]
  have hMove (t : I) (x : U) (hx : a ≤ f x.val) :
      f (G (t, x)) = f x.val + t.val * (a - f x.val) := by
    let c := f x.val
    let d := c + t.val * (a - c)
    have hc : c ∈ Ioo l u := ⟨ha.1.trans_le hx, lt_of_le_of_lt x.property hb.2⟩
    have hca : 0 ≤ c - a := sub_nonneg.mpr hx
    have hd₀ : a ≤ d := by
      have he := mul_nonneg (sub_nonneg.mpr t.property.2) hca
      dsimp [d]
      nlinarith
    have hd₁ : d ≤ c := add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos t.property.1 (sub_nonpos.mpr hx))
    have hd : d ∈ Ioo l u := ⟨ha.1.trans_le hd₀, hd₁.trans_lt hc.2⟩
    have he := regularBandFlow_height_eq f hf W Φ hΦ hZero hFlow hW x.val hc hd rfl
    change f (Φ (x.val, t.val * min 0 (a - c))) = d
    rw [min_eq_right (sub_nonpos.mpr hx), show t.val * (a - c) = d - c by dsimp [d]; ring]
    exact he
  have hIn (q : I × U) : G q ∈ U := by
    rcases le_total (f q.2.val) a with h | h
    · rw [show G q = q.2.val from hFix q.1 q.2 h]
      exact q.2.property
    · change f (G q) ≤ b
      rw [show f (G q) = f q.2.val + q.1.val * (a - f q.2.val) from hMove q.1 q.2 h]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
        q.1.property.1 (sub_nonpos.mpr h))).trans q.2.property
  have hEnd (x : U) : G (1, x) ∈ L := by
    rcases le_total (f x.val) a with h | h
    · rw [hFix 1 x h]
      exact h
    · change f (G (1, x)) ≤ a
      rw [hMove 1 x h]
      simp
  let r : C(U, L) := ⟨fun x => ⟨G (1, x), hEnd x⟩,
    (hG.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let H : C(I × U, U) := ⟨fun q => ⟨G q, hIn q⟩, hG.subtype_mk _⟩
  refine ⟨r, ⟨{ toHomotopy := ⟨H, ?_, fun _ => rfl⟩,
                  prop' := fun t x hx => Subtype.ext (hFix t x hx) }⟩⟩
  intro x
  apply Subtype.ext
  change Φ (x.val, (0 : ℝ) * min 0 (a - f x.val)) = x.val
  rw [zero_mul, hZero]

end

end Uniruledness.AbelianCover
