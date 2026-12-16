import Uniruledness.AbelianCover.EmbeddedBandWithEndCollars
import Uniruledness.AbelianCover.SmoothCircleRealParameter
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A framed attaching circle supplies both the attaching arc
and a smooth collar pointing out along a chosen normal ray. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)

local instance framedBandEndCollarsCircleDim : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

private def collarClamp (x : ℝ) := x * Real.smoothTransition (3 - x) * Real.smoothTransition (3 + x)

private theorem contDiff_collarClamp : ContDiff ℝ ∞ collarClamp :=
  (contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

private theorem collarClamp_eq (x : ℝ) (h₁ : -2 ≤ x) (h₂ : x ≤ 2) : collarClamp x = x := by
  unfold collarClamp
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 - x),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 + x), mul_one, mul_one]

private theorem abs_collarClamp_le (x : ℝ) : |collarClamp x| ≤ 3 := by
  by_cases h : |x| ≤ 3
  · rw [collarClamp, abs_mul, abs_mul,
      abs_of_nonneg (Real.smoothTransition.nonneg _), abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Real.smoothTransition.nonneg _))
      (Real.smoothTransition.le_one _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans h)
  · have h' := not_le.mp h
    rw [lt_abs] at h'
    rcases h' with h' | h'
    · rw [collarClamp, Real.smoothTransition.zero_of_nonpos (by linarith : 3 - x ≤ 0),
        mul_zero, zero_mul, abs_zero]
      norm_num
    · rw [collarClamp, Real.smoothTransition.zero_of_nonpos (by linarith : 3 + x ≤ 0),
        mul_zero, abs_zero]
      norm_num

variable {F V M : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace F M]

set_option maxHeartbeats 6300000 in
/-- Parametrize an end collar by a short arc of the framed core and
an affine normal ray. The collar extends smoothly to the plane
with image in the tube, and is an injective immersion on its
specified coordinate rectangle. -/
theorem exists_smooth_framed_band_end_collar
    (T : OpenPartialHomeomorph (Circle × V) M) {R δ : ℝ} (hδ : 0 < δ) (hδR : 3 * δ < R)
    (hSrc : T.source = univ ×ˢ ball (0 : V) R)
    (hT : ContMDiffOn ((𝓡 1).prod (J V)) (J F) ∞ T T.source)
    (hTi : ContMDiffOn (J F) ((𝓡 1).prod (J V)) ∞ T.symm T.target)
    (n : V) (hn : ‖n‖ = 1) (c m : ℝ) (hm : m ≠ 0)
    (α : ℝ → Circle) (hα : ContMDiff (J ℝ) (𝓡 1) ∞ α)
    (hαInj : InjOn α (Icc (-1) 1))
    (hαImm : ∀ u ∈ Icc (-1) 1, Injective (mfderiv (J ℝ) (𝓡 1) α u)) :
    let t := fun z : BandPlane => c + m * (bandCoordinates z).1
    let w := fun z : BandPlane => (bandCoordinates z).2
    let Q := {z | t z ∈ Icc (-1) 1 ∧ w z ∈ Icc (-1) 1}
    ∃ f : C(BandPlane, M), ContMDiff (J BandPlane) (J F) ∞ f ∧
      range f ⊆ T.target ∧ InjOn f Q ∧
      (∀ z ∈ Q, Injective (mfderiv (J BandPlane) (J F) f z)) ∧
      ∀ z ∈ Q, f z = T (α (w z), (δ * t z) • n) := by
  intro t w Q
  let A (z : BandPlane) := (α (collarClamp (w z)), (δ * collarClamp (t z)) • n)
  let f := T ∘ A
  have ht : ContDiff ℝ ∞ t := contDiff_const.add (contDiff_const.mul bandCoordinates.contDiff.fst)
  have hw : ContDiff ℝ ∞ w := bandCoordinates.contDiff.snd
  have hA : ContMDiff (J BandPlane) ((𝓡 1).prod (J V)) ∞ A :=
    (hα.comp (contDiff_collarClamp.comp hw).contMDiff).prodMk
      ((contDiff_const.mul (contDiff_collarClamp.comp ht)).smul contDiff_const).contMDiff
  have hSrcA (z : BandPlane) : A z ∈ T.source := by
    rw [hSrc]
    refine ⟨mem_univ _, ?_⟩
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, hn, mul_one,
      abs_mul, abs_of_pos hδ]
    exact (mul_le_mul_of_nonneg_left (abs_collarClamp_le _) hδ.le).trans_lt (by linarith)
  have hF : ContMDiff (J BandPlane) (J F) ∞ f :=
    hT.comp_contMDiff hA hSrcA
  let A₀ (z : BandPlane) := (α (w z), (δ * t z) • n)
  have hAeq (z : BandPlane) (hz : z ∈ Q) : A z = A₀ z := by
    dsimp [A, A₀]
    rw [collarClamp_eq _ (by linarith [hz.2.1]) (by linarith [hz.2.2]),
      collarClamp_eq _ (by linarith [hz.1.1]) (by linarith [hz.1.2])]
  refine ⟨⟨f, hF.continuous⟩, hF, ?_, ?_, ?_, fun z hz => congrArg T (hAeq z hz)⟩
  · rintro _ ⟨z, rfl⟩
    exact T.map_source (hSrcA z)
  · intro z hz v hv he
    have heA := T.injOn (hSrcA z) (hSrcA v) he
    rw [hAeq z hz, hAeq v hv] at heA
    have hW : w z = w v := hαInj hz.2 hv.2 (congrArg Prod.fst heA)
    have hN := congrArg Prod.snd heA
    have hN' : (δ * t z - δ * t v) • n = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact hN
    have hn' : n ≠ 0 := fun he => by simp [he] at hn
    have hT' : t z = t v := by
      have h := (smul_eq_zero.mp hN').resolve_right hn'
      exact mul_left_cancel₀ hδ.ne' (sub_eq_zero.mp h)
    apply bandCoordinates.injective
    exact Prod.ext (mul_left_cancel₀ hm (add_left_cancel hT')) hW
  · intro z hz
    have hAt : MDiffAt T (A z) :=
      (hT.contMDiffAt (T.open_source.mem_nhds (hSrcA z))).mdifferentiableAt (by simp)
    have hInvAt : MDiffAt T.symm (T (A z)) :=
      (hTi.contMDiffAt (T.open_target.mem_nhds (T.map_source (hSrcA z)))).mdifferentiableAt (by simp)
    have hTInj : Injective (mfderiv ((𝓡 1).prod (J V)) (J F) T (A z)) := by
      have hInv : T.symm ∘ T =ᶠ[𝓝 (A z)] id :=
        (T.open_source.eventually_mem (hSrcA z)).mono fun v hv => T.left_inv hv
      have hd := hInv.mfderiv_eq (I := (𝓡 1).prod (J V)) (I' := (𝓡 1).prod (J V))
      rw [mfderiv_comp _ hInvAt hAt, mfderiv_id] at hd
      exact (show LeftInverse (mfderiv (J F) ((𝓡 1).prod (J V)) T.symm (T (A z)))
        (mfderiv ((𝓡 1).prod (J V)) (J F) T (A z)) from fun v => DFunLike.congr_fun hd v).injective
    have htOpen : t z ∈ Ioo (-2) 2 := ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have hwOpen : w z ∈ Ioo (-2) 2 := ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have hAEq : A =ᶠ[𝓝 z] A₀ := by
      filter_upwards [ht.continuous.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds htOpen),
        hw.continuous.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hwOpen)] with v hv hwv
      change t v ∈ Ioo (-2) 2 at hv
      change w v ∈ Ioo (-2) 2 at hwv
      unfold A A₀
      rw [collarClamp_eq _ hwv.1.le hwv.2.le, collarClamp_eq _ hv.1.le hv.2.le]
    change Injective (mfderiv (J BandPlane) (J F) (T ∘ A) z)
    rw [mfderiv_comp z hAt ((hA z).mdifferentiableAt (by simp)), hAEq.mfderiv_eq]
    apply hTInj.comp
    have hαw : MDifferentiableAt (J BandPlane) (𝓡 1) (α ∘ w) z := ((hα.comp hw.contMDiff) z).mdifferentiableAt (by simp)
    have hNorm : ContDiff ℝ ∞ (fun v : BandPlane => (δ * t v) • n) :=
      (contDiff_const.mul ht).smul contDiff_const
    change Injective (mfderiv (J BandPlane) ((𝓡 1).prod (J V)) A₀ z)
    rw [show A₀ = fun v => ((α ∘ w) v, (δ * t v) • n) from rfl,
      mfderiv_prodMk hαw ((hNorm.contMDiff z).mdifferentiableAt (by simp)),
      mfderiv_comp z ((hα (w z)).mdifferentiableAt (by simp))
        ((hw.contMDiff z).mdifferentiableAt (by simp))]
    let W := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp bandCoordinates.toContinuousLinearMap
    let S := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp bandCoordinates.toContinuousLinearMap
    have hwD : mfderiv (J BandPlane) (J ℝ) w z = W := by
      rw [mfderiv_eq_fderiv]
      exact W.hasFDerivAt.fderiv
    have hNormD : mfderiv (J BandPlane) (J V) (fun v => (δ * t v) • n) z =
        ((δ * m) • S).smulRight n := by
      rw [mfderiv_eq_fderiv]
      have h₀ : HasFDerivAt t (m • S) z := (S.hasFDerivAt.const_mul m).const_add c
      have h₁ := (h₀.const_mul δ).smul_const n
      change fderiv ℝ (fun v => (δ * t v) • n) z = ((δ * m) • S).smulRight n
      simpa only [smul_smul] using h₁.fderiv
    rw [hwD, hNormD]
    intro v u he
    have hW : W v = W u := hαImm _ hz.2 (congrArg Prod.fst he)
    have hN : ((δ * m) * S v - (δ * m) * S u) • n = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact congrArg Prod.snd he
    have hn' : n ≠ 0 := fun he => by simp [he] at hn
    have hS : S v = S u := mul_left_cancel₀ (mul_ne_zero hδ.ne' hm)
      (sub_eq_zero.mp ((smul_eq_zero.mp hN).resolve_right hn'))
    exact bandCoordinates.injective (Prod.ext hS hW)

end

end Uniruledness.AbelianCover
