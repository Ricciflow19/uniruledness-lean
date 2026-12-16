import Uniruledness.AbelianCover.HeightBandRegularEndRetraction

/-! Retraction of a compact regular band to one end level. -/

namespace Uniruledness.AbelianCover

open Set
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]

private abbrev J (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

/-- Flow down a band contained in a regular window,
fixing the whole lower level. -/
theorem exists_compactRegularBand_retract_to_lower_level
    (f : M → ℝ) (hf : ContMDiff (J E) (J ℝ) ∞ f)
    {l u a b : ℝ} (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u) (hab : a ≤ b)
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → mfderiv (J E) (J ℝ) f x ≠ 0) :
    ∃ H : ContinuousMap.HomotopyEquiv ↥(f ⁻¹' Icc a b) {x : M // f x = a},
      ∀ x, (H.invFun x).val = x.val := by
  let V := f ⁻¹' Icc a b
  let L := {x : M // f x = a}
  obtain ⟨K, W, hK', hOff, hW, hUnit, _⟩ :=
    exists_compactlySupported_unitHeightVectorField_matching f hf hK isClosed_empty
      (empty_subset _) isOpen_empty (empty_subset _) hRegular (fun _ => 0) contMDiffOn_empty (by simp)
  obtain ⟨Φ, hΦ, hZero, hFlow, _⟩ :=
    exists_smooth_manifoldFlow_of_compact_support W hW hK' hOff
  let height (x : V) := f x.val
  let time (z : I × V) := z.1.val * (a - height z.2)
  let P (z : I × V) := Φ (z.2.val, time z)
  have hTime : Continuous time := (continuous_subtype_val.comp continuous_fst).mul
    (continuous_const.sub (hf.continuous.comp (continuous_subtype_val.comp continuous_snd)))
  have hP : Continuous P := hΦ.continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk hTime)
  have hTarget (z : I × V) : height z.2 + time z ∈ Icc a b := by
    have h₀ := mul_nonneg (sub_nonneg.mpr z.1.property.2) (sub_nonneg.mpr z.2.property.1)
    have h₁ := mul_nonpos_of_nonneg_of_nonpos z.1.property.1 (sub_nonpos.mpr z.2.property.1)
    change a ≤ height z.2 + time z ∧ height z.2 + time z ≤ b
    dsimp [time, height]
    exact ⟨by nlinarith, by nlinarith [z.2.property.2]⟩
  have hHeight (z : I × V) : f (P z) = height z.2 + time z := by
    change f (Φ (z.2.val, time z)) = height z.2 + time z
    have h := regularBandFlow_height_eq f hf W Φ hΦ hZero hFlow
      (fun x hx => hUnit x (Ioo_subset_Icc_self hx)) z.2.val
      ⟨ha.1.trans_le z.2.property.1, z.2.property.2.trans_lt hb.2⟩
      ⟨ha.1.trans_le (hTarget z).1, (hTarget z).2.trans_lt hb.2⟩ rfl
    rw [show height z.2 + time z - f z.2.val = time z by
      change height z.2 + time z - height z.2 = time z
      ring] at h
    exact h
  have hBand (z : I × V) : P z ∈ V := by
    change f (P z) ∈ Icc a b
    rw [hHeight]
    exact hTarget z
  have hLevel (x : V) : f (P (1, x)) = a := by
    rw [hHeight]
    change height x + 1 * (a - height x) = a
    ring
  let r : C(V, L) := ⟨fun x => ⟨P (1, x), hLevel x⟩,
    (hP.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let j : C(L, V) := ⟨fun x => ⟨x.val, ⟨x.property.ge, x.property.trans_le hab⟩⟩,
    continuous_subtype_val.subtype_mk _⟩
  have hFix : r.comp j = ContinuousMap.id L := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    change Φ (x.val, 1 * (a - f x.val)) = x.val
    rw [x.property, sub_self, mul_zero, hZero]
  let H : (ContinuousMap.id V).Homotopy (j.comp r) :=
    ⟨⟨fun z => ⟨P z, hBand z⟩, hP.subtype_mk _⟩, fun x => Subtype.ext (by
      change Φ (x.val, 0 * (a - height x)) = x.val
      rw [zero_mul, hZero]), fun _ => rfl⟩
  exact ⟨⟨r, j, ⟨H.symm⟩, hFix.symm ▸ ContinuousMap.Homotopic.refl _⟩, fun _ => rfl⟩

end

end Uniruledness.AbelianCover
