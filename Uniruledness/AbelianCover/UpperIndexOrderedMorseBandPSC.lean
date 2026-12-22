import Uniruledness.AbelianCover.IndexOrderedMorseBandCut
import Uniruledness.AbelianCover.RegularLevelProductCollar
import Uniruledness.AbelianCover.MorseBandFromBordism
import Mathlib.Topology.MetricSpace.Thickening

/-! Positive scalar curvature can be propagated from the
round end through the high-index part of an ordered band. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev R := 𝓘(ℝ, ℝ)

section Collar

variable {E F H K W P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace W] [TopologicalSpace P] [ChartedSpace H W] [ChartedSpace K P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {f : W → ℝ} {a : ℝ}

/-- Reversing time in a product collar gives a collar for
the negated height. -/
def HeightProductCollar.neg (C : HeightProductCollar I J (P := P) f a) :
    HeightProductCollar I J (P := P) (-f) (-a) := by
  let U : Opens ℝ := ⟨(fun x : ℝ => -x) ⁻¹' C.interval, C.interval.isOpen.preimage continuous_neg⟩
  let s (x : U) : C.interval := ⟨-x.val, x.property⟩
  let r (x : C.interval) : U := ⟨-x.val, by simp [U]⟩
  let D : U ≃ₘ^∞⟮R, R⟯ C.interval :=
    { toFun := s
      invFun := r
      left_inv := fun x => Subtype.ext (neg_neg x.val)
      right_inv := fun x => Subtype.ext (neg_neg x.val)
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff C.interval s).mp contMDiff_subtype_val.neg
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff U r).mp contMDiff_subtype_val.neg }
  refine
    { region := C.region
      interval := U
      level_mem := by change -(-a) ∈ C.interval; simpa only [neg_neg] using C.level_mem
      identify := ((Diffeomorph.refl J P ∞).prodCongr D).trans C.identify
      height_eq := ?_
      covers_level := fun x hx => C.covers_level x (neg_injective hx) }
  intro x
  change -f (C.identify (x.1, s x.2)).val = x.2.val
  rw [C.height_eq]
  exact neg_neg x.2.val

end Collar

/-- A compact interval can be thickened slightly without
collecting any new points of a specified finite set. -/
theorem exists_larger_interval_with_same_finite_points
    {C : Set ℝ} (hC : C.Finite) {a b : ℝ} (hab : a ≤ b) :
    ∃ ε > 0, C ∩ Icc (a - ε) (b + ε) ⊆ Icc a b := by
  let S := C \ Icc a b
  have hS : IsClosed S := (hC.subset sdiff_subset).isClosed
  have hSub : Icc a b ⊆ Sᶜ := fun _ hx hy => hy.2 hx
  obtain ⟨δ, hδ, hThick⟩ := isCompact_Icc.exists_thickening_subset_open hS.isOpen_compl hSub
  refine ⟨δ / 2, half_pos hδ, fun x hx => ?_⟩
  have hNear : x ∈ thickening δ (Icc a b) := by
    by_cases hl : x < a
    · refine mem_thickening_iff.mpr ⟨a, left_mem_Icc.mpr hab, ?_⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hl)]
      have hLow := hx.2.1
      linarith
    by_cases hu : b < x
    · refine mem_thickening_iff.mpr ⟨b, right_mem_Icc.mpr hab, ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu)]
      have hHigh := hx.2.2
      linarith
    · exact mem_thickening_iff.mpr ⟨x, ⟨le_of_not_gt hl, le_of_not_gt hu⟩, by simpa using hδ⟩
  exact by_contra fun h => hThick hNear ⟨hx.1, h⟩

private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold (Model I) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

set_option maxHeartbeats 10000000 in
/-- The round upper end gives PSC on a regular cut below
all the critical points of index at least three. A
maximal-index point adds a round component in this direction. -/
theorem exists_psc_at_high_index_cut_below_round_end
    (f : M → ℝ) (hf : ContMDiff (Model I) R ∞ f) {a b : ℝ} (hab : a < b)
    {d : ℕ} (hDim : Fintype.card I = d + 1) (hd : 1 < d)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFin : {x | mfderiv (Model I) R f x = 0}.Finite)
    (hInj : InjOn f {x | mfderiv (Model I) R f x = 0})
    (hRa : ∀ x, f x = a → mfderiv (Model I) R f x ≠ 0)
    (hHess : ∀ x, mfderiv (Model I) R f x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x) 0).det)
    (hOrder : ∀ x y, mfderiv (Model I) R f x = 0 → mfderiv (Model I) R f y = 0 →
      f x < f y → morseCriticalIndex (I := I) f x ≤ morseCriticalIndex (I := I) f y)
    (C : HeightProductCollar (Model I) (𝓡 d) (P := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) f b) :
    ∃ c ∈ Ioo a b, ∃ B : RegularLevelAtlas (I := I) (-f) (-c) d,
      B.HasPositiveScalarCurvature ∧ (∀ x, f x = c → mfderiv (Model I) R f x ≠ 0) ∧
      ∀ x, mfderiv (Model I) R f x = 0 → f x ∈ Icc a b →
        (c < f x ↔ 3 ≤ morseCriticalIndex (I := I) f x) := by
  have hRb (x : M) (hx : f x = b) : mfderiv (Model I) R f x ≠ 0 :=
    regularLevel_mfderiv_ne_zero_of_productCollar hf C.region C.interval C.identify C.height_eq
      ⟨x, C.covers_level x hx⟩
  obtain ⟨c, hc, hRc, hCut⟩ := exists_regular_cut_of_index_ordered_morse_band f hab hFin hInj hRa hRb hOrder 3
  let g : M → ℝ := -f
  have hg : ContMDiff (Model I) R ∞ g := hf.neg
  have hCritEq (x : M) : mfderiv (Model I) R g x = 0 ↔ mfderiv (Model I) R f x = 0 := by
    let dg : (I → ℝ) →L[ℝ] ℝ := mfderiv (Model I) R g x
    let df : (I → ℝ) →L[ℝ] ℝ := mfderiv (Model I) R f x
    have he : dg = -df := mfderiv_neg
    change dg = 0 ↔ df = 0
    rw [he, neg_eq_zero]
  have hS (x : M) (hx : g x = -b) : mfderiv (Model I) R g x ≠ 0 :=
    fun h => hRb x (neg_injective hx) ((hCritEq x).mp h)
  have hT (x : M) (hx : g x = -c) : mfderiv (Model I) R g x ≠ 0 :=
    fun h => hRc x (neg_injective hx) ((hCritEq x).mp h)
  let S := f '' {x | mfderiv (Model I) R f x = 0}
  obtain ⟨ε, hε, hSep⟩ := exists_larger_interval_with_same_finite_points (hFin.image f) hc.2.le
  let l := -b - ε
  let u := -c + ε
  have hKSet : g ⁻¹' Icc l u = f ⁻¹' Icc (c - ε) (b + ε) := by
    ext x
    change (l ≤ -f x ∧ -f x ≤ u) ↔ (c - ε ≤ f x ∧ f x ≤ b + ε)
    dsimp [l, u]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hMorse (x : M) (hx : g x ∈ Icc l u) (hxc : mfderiv (Model I) R g x = 0) :
      HasPSCMorseChart (I := I) g x d ∨ HasMinimumMorseChart (I := I) g x d := by
    have hF := (hCritEq x).mp hxc
    have hBand' : x ∈ f ⁻¹' Icc (c - ε) (b + ε) :=
      hKSet ▸ (show x ∈ g ⁻¹' Icc l u from hx)
    have hIn : f x ∈ Icc c b := hSep ⟨⟨x, hF, rfl⟩, hBand'⟩
    have hlt : c < f x := lt_of_le_of_ne hIn.1 (fun he => hRc x he.symm hF)
    have hBand : f x ∈ Icc a b := ⟨hc.1.le.trans hIn.1, hIn.2⟩
    rcases (morseCriticalIndex_le_card (I := I) f x).lt_or_eq with hIdx | hIdx
    · exact Or.inl (hasPSCMorseChart_neg_of_morseCriticalIndex f hf hDim hF (hHess x hF)
        ((hCut x hF hBand).2.mp hlt) hIdx)
    · exact Or.inr (hasMinimumMorseChart_neg_of_maximal_morseCriticalIndex f hf hDim hF (hHess x hF) hIdx)
  have hDistinct : InjOn g {x | g x ∈ Icc l u ∧ mfderiv (Model I) R g x = 0} :=
    fun x hx y hy he => hInj ((hCritEq x).mp hx.2) ((hCritEq y).mp hy.2) (neg_injective he)
  obtain ⟨A⟩ := exists_regularLevelAtlas g (-b) d hDim hg hS
  obtain ⟨B⟩ := exists_regularLevelAtlas g (-c) d hDim hg hT
  let := A.chartedSpace
  let := B.chartedSpace
  let C' := C.neg
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hl : -b ∈ Ioo l u := by dsimp [l, u]; constructor <;> linarith [hc.2]
  have hu : -c ∈ Ioo l u := by dsimp [l, u]; constructor <;> linarith [hc.2]
  refine ⟨c, hc, B, ?_, hRc, fun x hCrit hBand => (hCut x hCrit hBand).2⟩
  have hFinG : {x | g x ∈ Icc l u ∧ mfderiv (Model I) R g x = 0}.Finite :=
    hFin.subset (fun x hx => (hCritEq x).mp hx.2)
  exact psc_of_compact_morseBand_allowing_minima g hg hd hDim (hKSet.symm ▸ hCompact _ _)
    hFinG hDistinct hMorse hl hu (neg_lt_neg hc.2) hS hT A B
    (A.psc_of_roundSphere hd
      (A.productCollarDiffeomorph C'.region C'.interval C'.level_mem C'.identify C'.height_eq C'.covers_level).symm)

end

end Uniruledness.AbelianCover
