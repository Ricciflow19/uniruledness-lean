import Uniruledness.AbelianCover.CompactRegularEndDouble
import Uniruledness.AbelianCover.CompactEnvelopeCountableAvoidance
import Uniruledness.AbelianCover.ProperMorseBackwardSheetAvoidanceData
import Uniruledness.AbelianCover.HeightBandRegularEndRetraction
import Uniruledness.AbelianCover.MorseBandRelativeFlowPushDown

/-! Maps from compact coordinate domains of dimension
smaller than the high Morse indices can be moved below
the high-index part, with low marked values linked by a
homotopy entirely in the lower band. -/

namespace Uniruledness.AbelianCover

open Filter Function Module Set Topology TopologicalSpace
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {ι D M : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (ι : Type*) [Fintype ι] := 𝓘(ℝ, ι → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 1700 in
/-- The avoidance homotopy moves a map into the lower
padded band and keeps the marked part in that band. -/
theorem exists_low_dimensional_map_homotopy_into_padded_lower_morse_band
    (f : M → ℝ) (hf : ContMDiff (J ι) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J ι) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (J ι) R f p = 0})
    (hMorse : ∀ p, mfderiv (J ι) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := ι) f p) 0).det)
    {a c b η : ℝ} (hη : 0 < η) (hac : a + η ≤ c - η) (hcb : c + η ≤ b - η)
    (hRegA : ∀ y, f y ∈ Icc (a - η) (a + η) → mfderiv (J ι) R f y ≠ 0)
    (hRegB : ∀ y, f y ∈ Icc (b - η) (b + η) → mfderiv (J ι) R f y ≠ 0)
    (hRegC : ∀ y, f y ∈ Icc (c - η) (c + η) → mfderiv (J ι) R f y ≠ 0)
    (hIndex : ∀ y, f y ∈ Icc c b → mfderiv (J ι) R f y = 0 →
      finrank ℝ D < morseCriticalIndex («I» := ι) f y)
    (F : C(D, ↥(f ⁻¹' Icc a b)))
    {K L : Set D} (hK : IsCompact K) (hL : IsCompact L) (hLK : L ⊆ K)
    (hFL : ∀ x ∈ L, f (F x).val ≤ c) :
    ∃ (G : C(K, ↥(f ⁻¹' Icc (a - η / 2) (c + η / 2))))
      (H : (⟨fun x : K => ⟨(F x.val).val,
          ⟨by linarith [(F x.val).property.1], by linarith [(F x.val).property.2]⟩⟩,
          (continuous_subtype_val.comp (F.continuous.comp continuous_subtype_val)).subtype_mk _⟩ :
          C(K, ↥(f ⁻¹' Icc (a - η / 2) (b + η / 2)))).Homotopy
        ((heightBandLowerInclusion f (by linarith : c + η / 2 ≤ b + η / 2)).comp G)),
      ∀ t (x : K), x.val ∈ L → f (H (t, x)).val ≤ c + η / 2 := by
  classical
  let ε := η / 2
  have hε : 0 < ε := half_pos hη
  have hεη : ε < η := half_lt_self hη
  have habSep : a + η ≤ b - η := by linarith
  have hac' : a - ε ≤ c + ε := by linarith
  have hcb' : c + ε ≤ b + ε := by linarith
  let V : Opens M := ⟨f ⁻¹' Ioo (a - η) (b + η), isOpen_Ioo.preimage hf.continuous⟩
  obtain ⟨d, hComp, hT2, hMan, hIncl⟩ :=
    exists_compact_double_of_regular_ended_height_band f hf hη habSep (hCompact _ _)
      (fun x hx => hx.elim (hRegA x) (hRegB x))
  let N := OpenOverlapGlue d
  letI : ChartedSpace (ι → ℝ) N := openOverlapChartedSpace (E := ι → ℝ) d
  letI : CompactSpace N := hComp
  letI : T2Space N := hT2
  let : IsManifold (J ι) ∞ N := hMan
  let i : V → N := openOverlapGlueInl d
  let F' : C(D, V) := ⟨fun x => ⟨(F x).val,
    ⟨by linarith [(F x).property.1], by linarith [(F x).property.2]⟩⟩,
    (continuous_subtype_val.comp F.continuous).subtype_mk _⟩
  let hV (y : V) := f y.val
  have hVCont : Continuous hV := hf.continuous.comp continuous_subtype_val
  let G₀ := hV ⁻¹' Ioo (a - ε) (b + ε)
  let H₀ := hV ⁻¹' Iio (c + ε)
  have hG₀ : IsOpen G₀ := isOpen_Ioo.preimage hVCont
  have hH₀ : IsOpen H₀ := isOpen_Iio.preimage hVCont
  have hF'G : MapsTo F' K G₀ := by
    intro x _
    change f (F x).val ∈ Ioo (a - ε) (b + ε)
    exact ⟨by linarith [(F x).property.1], by linarith [(F x).property.2]⟩
  have hF'H : MapsTo F' L H₀ := fun x hx => by
    change f (F x).val < c + ε
    linarith [hFL x hx]
  obtain ⟨W, Φ, hW, hΦ, hZero, hFlow, hAdd, hNonneg, hPos, hSheets⟩ :=
    exists_properMorse_gradientFlow_with_countable_backward_sheets f hf hCompact hFinite hMorse
      (c + ε) (b + ε)
  let S := {p | mfderiv (J ι) R f p = 0 ∧ f p ∈ Icc (c + ε) (b + ε)}
  have hSF : S.Finite := hFinite.subset (fun _ hx => hx.1)
  let : Finite S := hSF.to_subtype
  have hSheet (p : S) := hSheets p.val p.property.1 V
  choose n hn B j hj hRep using hSheet
  have hIdx (p : S) : finrank ℝ D < morseCriticalIndex («I» := ι) f p.val := by
    have hTop : f p.val ≤ b := by
      by_contra! h
      exact hRegB p.val ⟨by linarith, by linarith [p.property.2.2]⟩ p.property.1
    exact hIndex p.val ⟨by linarith [p.property.2.1], hTop⟩ p.property.1
  have hDim (k : S × ℕ) : finrank ℝ D + n k.1 < finrank ℝ (ι → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card]
    linarith [hn k.1, hIdx k.1]
  obtain ⟨A, hAvoid, hA₀, hA_G, hA_H⟩ :=
    exists_homotopy_avoiding_countable_images_in_open_embedding i (openOverlapGlueInl_isOpenEmbedding d)
      hIncl F' hK hL hG₀ hH₀ hF'G hF'H (fun k : S × ℕ => n k.1)
      (fun k => B k.1 k.2) (fun k => j k.1 k.2) (fun k => hj k.1 k.2) hDim
  let Wide := f ⁻¹' Icc (a - ε) (b + ε)
  let Q : C(K, Wide) :=
    ⟨fun x => ⟨(A (1, x)).val, Ioo_subset_Icc_self (hA_G 1 x)⟩,
      (continuous_subtype_val.comp (A.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hQ (x : K) (p : S) : ¬ Tendsto (fun t => Φ ((Q x).val, t)) atBot (𝓝 p.val) := by
    intro h
    have hA : A (1, x) ∈ {z : V | Tendsto (fun t => Φ (z.val, t)) atBot (𝓝 p.val)} := h
    rw [hRep p] at hA
    obtain ⟨m, y, hy⟩ := mem_iUnion.mp hA
    exact hAvoid x (p, m) y hy.symm
  have hSlope (y : M) (hy : f y = c + ε) : (0 : ℝ) < mfderiv (J ι) R f y (W y) :=
    hPos y ⟨hy.ge, hy.trans_le hcb'⟩ (hRegC y ⟨by linarith, by linarith [hεη]⟩)
  obtain ⟨Q', ⟨P⟩⟩ := exists_homotopicRel_into_lower_morse_band_of_avoiding_critical_sheets
    f hf W hW Φ hΦ hZero hFlow hAdd hNonneg hac' hcb' (hCompact _ _) hDistinct hPos hSlope Q
      (fun x _ p hp hCrit => hQ x ⟨p, hCrit, hp⟩)
  let F₀ : C(K, Wide) :=
    ⟨fun x => ⟨(F x.val).val,
      ⟨by linarith [(F x.val).property.1], by linarith [(F x.val).property.2]⟩⟩,
      (continuous_subtype_val.comp (F.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  let H : F₀.Homotopy Q :=
    ⟨⟨fun z => ⟨(A z).val, Ioo_subset_Icc_self (hA_G z.1 z.2)⟩,
      (continuous_subtype_val.comp A.continuous).subtype_mk _⟩,
      fun x => Subtype.ext (congrArg (fun v : V => v.val) (hA₀ x)), fun _ => rfl⟩
  refine ⟨Q', H.trans P.toHomotopy, ?_⟩
  intro t x hx
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · have hBound (u : I) : f (A (u, x)).val ≤ c + ε :=
      le_of_lt (hA_H u x hx : f (A (u, x)).val < c + ε)
    exact hBound _
  · have hBound : f (Q x).val ≤ c + ε :=
      le_of_lt (hA_H 1 x hx : f (A (1, x)).val < c + ε)
    rw [show P.toHomotopy (_, x) = Q x from P.prop _ x hBound]
    exact hBound

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 1700 in
/-- A map of a compact coordinate domain into a compact
Morse band can be replaced by a map into its lower band
when all upper critical indices exceed the source
dimension. On the compact marked subset, the old and
new values are joined by a homotopy in the lower band. -/
theorem exists_low_dimensional_map_into_lower_morse_band
    (f : M → ℝ) (hf : ContMDiff (J ι) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J ι) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (J ι) R f p = 0})
    (hMorse : ∀ p, mfderiv (J ι) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := ι) f p) 0).det)
    {a c b η : ℝ} (hη : 0 < η) (hac : a + η ≤ c - η) (hcb : c + η ≤ b - η)
    (hRegA : ∀ y, f y ∈ Icc (a - η) (a + η) → mfderiv (J ι) R f y ≠ 0)
    (hRegB : ∀ y, f y ∈ Icc (b - η) (b + η) → mfderiv (J ι) R f y ≠ 0)
    (hRegC : ∀ y, f y ∈ Icc (c - η) (c + η) → mfderiv (J ι) R f y ≠ 0)
    (hIndex : ∀ y, f y ∈ Icc c b → mfderiv (J ι) R f y = 0 →
      finrank ℝ D < morseCriticalIndex («I» := ι) f y)
    (F : C(D, ↥(f ⁻¹' Icc a b)))
    {K L : Set D} (hK : IsCompact K) (hL : IsCompact L) (hLK : L ⊆ K)
    (hFL : ∀ x ∈ L, f (F x).val ≤ c) :
    ∃ (G : C(K, ↥(f ⁻¹' Icc a c))) (H : C(↥unitInterval × L, ↥(f ⁻¹' Icc a c))),
      ∀ x : L, (H (0, x)).val = (F x.val).val ∧ H (1, x) = G ⟨x.val, hLK x.property⟩ := by
  let ε := η / 2
  obtain ⟨G, H, hH⟩ := exists_low_dimensional_map_homotopy_into_padded_lower_morse_band
    f hf hCompact hFinite hDistinct hMorse hη hac hcb hRegA hRegB hRegC hIndex F hK hL hLK hFL
  obtain ⟨r, hr⟩ := exists_height_band_retraction_of_regular_end_windows f hf
    (by linarith : a ≤ c) (half_pos hη) (half_lt_self hη) (hCompact _ _)
    (fun x hx => hx.elim (hRegA x) (hRegC x)) hac
  let B : C(↥unitInterval × L, ↥(f ⁻¹' Icc (a - ε) (c + ε))) :=
    ⟨fun z => ⟨(H (z.1, ⟨z.2.val, hLK z.2.property⟩)).val,
      (H (z.1, ⟨z.2.val, hLK z.2.property⟩)).property.1,
      hH z.1 ⟨z.2.val, hLK z.2.property⟩ z.2.property⟩,
      (continuous_subtype_val.comp (H.continuous.comp (continuous_fst.prodMk
        ((continuous_inclusion hLK).comp continuous_snd)))).subtype_mk _⟩
  refine ⟨r.comp G, r.comp B, fun x => ⟨?_, ?_⟩⟩
  · let y : ↥(f ⁻¹' Icc a c) := ⟨(F x.val).val, (F x.val).property.1, hFL x.val x.property⟩
    have hy : (B (0, x)).val = y.val := congrArg Subtype.val (H.apply_zero ⟨x.val, hLK x.property⟩)
    change (r (B (0, x))).val = y.val
    have hz : B (0, x) = ⟨y.val, by
        exact ⟨(sub_le_self a (half_pos hη).le).trans y.property.1, y.property.2.trans (le_add_of_nonneg_right (half_pos hη).le)⟩⟩ := Subtype.ext hy
    rw [hz, hr]
  · apply congrArg r
    apply Subtype.ext
    exact congrArg (fun z : ↥(f ⁻¹' Icc (a - ε) (b + ε)) => z.val)
      (H.apply_one ⟨x.val, hLK x.property⟩)

end

end Uniruledness.AbelianCover
