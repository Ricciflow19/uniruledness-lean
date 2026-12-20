import Uniruledness.AbelianCover.FramedCircleSurgeryNativeBeltFlow
import Uniruledness.AbelianCover.FramedTwoSphereSurgeryUniqueMorseConnection
import Uniruledness.AbelianCover.TransverseIndexTwoThreeCancellation
import Uniruledness.AbelianCover.TransverseIntersectionModelChange

/-! A framed two-sphere surgery whose attaching sphere crosses the
native circle-surgery belt once cancels the original index-two trace. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ
private abbrev S := J (Fin 7 → ℝ)
private abbrev L := J (Fin 6 → ℝ)
private abbrev H := J (Euc 6)
private abbrev Belt := sphere (0 : Euc 5) 1
private abbrev Core := sphere (0 : Euc 3) 1

local instance nativeCancellationBeltDimension : Fact (finrank ℝ (Euc 5) = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
local instance nativeCancellationCoreDimension : Fact (finrank ℝ (Euc 3) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {M Y Z : Type} [TopologicalSpace M] [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace (Euc 6) M] [ChartedSpace (Euc 6) Y] [ChartedSpace (Euc 6) Z]

set_option maxHeartbeats 53000000 in
set_option synthInstance.maxHeartbeats 1450000 in
/-- The two native marked surgery traces cancel when their specified
belt and framed attaching sphere meet transversely at exactly one point. -/
theorem exists_native_circle_dualSphere_cancellation
    {τ a σ r : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hσ : 0 < σ) (hr : 0 < r)
    (belt : Belt → Y) (attach : Core → Y)
    (hTrace : HasFramedCircleSurgeryNativeBeltFlow (M := M) τ a Y belt)
    (hTrace₂ : HasFramedTwoSphereSurgeryNativeTraceFlow (M := Y) σ r attach Z)
    (he : ContMDiff (𝓡 4) H ∞ belt) (hj : ContMDiff (𝓡 2) H ∞ attach)
    (hE : IsClosedEmbedding belt) (hJ : IsClosedEmbedding attach)
    (v : Belt) (w : Core) (hMeet : belt v = attach w)
    (hUnique : ∀ z : Core, attach z ∈ range belt → z = w)
    (hTrans : IsTransverseIntersectionAt (D := Euc 4) (D' := Euc 2) (F := Euc 6) belt attach v w) :
    Nonempty (M ≃ₘ^∞⟮H, H⟯ Z) := by
  obtain ⟨N, tN, cN, mN, hHausN, hSigmaN, f, p, A, hf, hHeight, hCrit, hCompact, hPos,
    ⟨Kp, U, hpK, hKp₀, hKp, hKpi, hKpF, hU, hpU, hUK, hPMatch⟩,
    A₀, A₁, D₀, D₁, hBelt⟩ := hTrace
  let := tN
  let := cN
  let := mN
  let : T2Space N := hHausN
  let : SigmaCompactSpace N := hSigmaN
  let := A₀.chartedSpace
  let := A₁.chartedSpace
  let δ := min (a ^ 2 / 4) (τ / 2)
  have hδ := lt_min (by positivity : 0 < a ^ 2 / 4) (half_pos hτ)
  have hδa : δ ≤ a ^ 2 / 4 := min_le_left _ _
  have hδτ : δ ≤ τ / 2 := min_le_right _ _
  have hK := hCompact (-τ) (τ + δ) (by linarith [sq_pos_of_pos ha]) (by linarith [sq_pos_of_pos ha])
  have hRf (x : N) (hx : f x ∈ Icc (τ - δ) (τ + δ)) :
      (0 : ℝ) < mfderiv S R f x (A.field x) := by
    apply hPos x ⟨by linarith [hx.1, sq_nonneg a], by linarith [hx.2, sq_nonneg a]⟩
    intro he
    rw [he, hHeight] at hx
    linarith [hx.1]
  have hCrit' (x : N) (hx : mfderiv S R f x = 0) : x = p := by
    have h : x ∈ {z | mfderiv S R f z = 0} := hx
    rw [hCrit] at h
    exact mem_singleton_iff.mp h
  have hR₀ (x : N) (hx : f x = -τ) : mfderiv S R f x ≠ 0 := by
    intro h
    rw [hCrit' x h, hHeight] at hx
    linarith
  have hp : f p ∈ Ioo (-τ) τ := by rw [hHeight]; exact ⟨neg_lt_zero.mpr hτ, hτ⟩
  have hSingle : ∃! z : Core, Tendsto (fun t => A.flow ((D₁.symm.symm (attach z)).val, t)) atBot (𝓝 p) := by
    refine ⟨w, ?_, ?_⟩
    · exact (hBelt (attach w)).mpr ⟨v, hMeet⟩
    · intro z hz
      exact hUnique z ((hBelt _).mp hz)
  obtain ⟨W, tW, cW, mW, hHaus, hSigma, F, P, q, G, hF, hpS, hpF, hqF, hP, hPi, hPS,
    hPf, hCritF, hC, _, _, ⟨x, hx, hxP, hxQ, hUniqueOrbit⟩, ⟨c, hpC, hLeft⟩,
    ⟨Kq, hKq, hKqi, hKq₀, hKqF, Uq, hUq, hqUq, hUqK, hQMatch⟩, hWide,
    ⟨l, u, hMid, hMK, hMPos⟩, ⟨B, Dm, _, hBack, hForward⟩, C₀, C₁, hD₀, hD₁⟩ :=
    exists_framedTwoSphereSurgery_unique_connection_of_native_trace f hf A hδ hσ hr hK hRf hR₀ p hp A₀ A₁
      (D₁ (attach w)) attach hTrace₂ D₁.symm hSingle
  let := tW
  let := cW
  let := mW
  let : T2Space W := hHaus
  let : SigmaCompactSpace W := hSigma
  let := B.chartedSpace
  let := C₀.chartedSpace
  let := C₁.chartedSpace
  let p₁ := P p
  have hCritBand : {z | F z ∈ Icc (-τ) (τ - -σ + σ) ∧ mfderiv S R F z = 0} = {p₁, q} := by
    ext z
    constructor
    · intro hz
      have hz' : z ∈ {x | mfderiv S R F x = 0} := hz.2
      rw [hCritF] at hz'
      rcases hz' with ⟨y, ⟨_, hd⟩, rfl⟩ | rfl
      · exact Or.inl (congrArg P (hCrit' y hd))
      · exact Or.inr (mem_singleton _)
    · intro hz
      have hz' : z ∈ P '' {y | y ∈ P.source ∧ mfderiv S R f y = 0} ∪ {q} := by
        rcases hz with rfl | rfl
        · exact Or.inl ⟨p, ⟨hpS, by change p ∈ {z | mfderiv S R f z = 0}; rw [hCrit]; simp⟩, rfl⟩
        · exact Or.inr (mem_singleton _)
      have hzCrit : z ∈ {y | mfderiv S R F y = 0} := hCritF.symm ▸ hz'
      refine ⟨?_, hzCrit⟩
      rcases hz with rfl | rfl
      · rw [hpF, hHeight]
        constructor <;> linarith
      · rw [hqF]
        constructor <;> linarith
  have hPos₀ (y : N) (hy : f y ∈ Icc (-τ) τ) (hne : y ≠ p) :
      (0 : ℝ) < mfderiv S R f y (A.field y) := by
    exact hPos y ⟨by linarith [hy.1, sq_nonneg a], by linarith [hy.2, sq_nonneg a]⟩ hne
  obtain ⟨ξ, hξ, hWPos⟩ := hWide hPos₀
  have hpA : F p₁ < τ := hpF.symm ▸ hp.2
  have haQ : τ < F q := by rw [hqF]; linarith
  have hT₀ : -τ < F p₁ := hpF.symm ▸ hp.1
  have hUpperQ : F q < τ - -σ + σ := by rw [hqF]; linarith
  have hPos' (y : W) (hy : F y ∈ Ioo (F p₁) (F q)) :
      (0 : ℝ) < mfderiv S R F y (G.field y) :=
    hWPos y ⟨hT₀.le.trans hy.1.le, hy.2.le.trans (le_add_of_nonneg_right hξ.le)⟩
      (fun he => hy.1.ne (congrArg F he).symm) (fun he => hy.2.ne (congrArg F he))
  let U₁ := U ∩ (P.source ∩ f ⁻¹' Iio c)
  have hU₁ : IsOpen U₁ := hU.inter (P.open_source.inter (isOpen_Iio.preimage hf.continuous))
  have hpU₁ : p ∈ U₁ := ⟨hpU, hpS, hpC⟩
  have hU₁P : U₁ ⊆ P.source := inter_subset_right.trans inter_subset_left
  have hU₁K : U₁ ⊆ Kp.source := inter_subset_left.trans hUK
  have hMatch (y : N) (hy : y ∈ U₁) : G.field (P y) =
      openChartPushforwardField P (morseChartGradientField (F := Fin 7 → ℝ) Kp) (P y) := by
    rw [hLeft y hy.2.1 hy.2.2, openChartPushforwardField_apply_source P A.field hy.2.1,
      openChartPushforwardField_apply_source P (morseChartGradientField (F := Fin 7 → ℝ) Kp) hy.2.1,
      hPMatch y hy.1]
  obtain ⟨hKp', hKpi', hKp₀', hKpF', hUp, hpUp, hUpK, hPMatch'⟩ :=
    transported_quadraticMorseChart_matching_field f F P Kp hP hPi hKp hKpi hKp₀
      (fun y hy => (hPf y hy).trans (zero_add _).symm) hKpF G.field hU₁ hpU₁ hU₁P hU₁K hMatch
  let e' := (Dm ∘ D₁) ∘ belt
  let j' := (Dm ∘ D₁) ∘ attach
  have hBack' : range e' = {z | Tendsto (fun t => G.flow (z.val, t)) atBot (𝓝 p₁)} := by
    ext z
    obtain ⟨y, rfl⟩ := Dm.surjective z
    obtain ⟨y, rfl⟩ := D₁.surjective y
    change Dm (D₁ y) ∈ range e' ↔ Tendsto (fun t => G.flow ((Dm (D₁ y)).val, t)) atBot (𝓝 p₁)
    rw [hBack, hBelt]
    exact ⟨fun ⟨v, he⟩ => ⟨v, D₁.injective (Dm.injective he)⟩,
      fun ⟨v, he⟩ => ⟨v, congrArg (Dm ∘ D₁) he⟩⟩
  have hForward' : range j' = {z | Tendsto (fun t => G.flow (z.val, t)) atTop (𝓝 q)} := by
    ext z
    obtain ⟨y, rfl⟩ := Dm.surjective z
    obtain ⟨y, rfl⟩ := D₁.surjective y
    change Dm (D₁ y) ∈ range j' ↔ Tendsto (fun t => G.flow ((Dm (D₁ y)).val, t)) atTop (𝓝 q)
    rw [hForward, D₁.symm_apply_apply]
    exact ⟨fun ⟨v, he⟩ => ⟨v, D₁.injective (Dm.injective he)⟩,
      fun ⟨v, he⟩ => ⟨v, congrArg (Dm ∘ D₁) he⟩⟩
  have hTrans' : IsTransverseIntersectionAt (D := Euc 4) (D' := Euc 2) (F := Fin 6 → ℝ)
      e' j' v w :=
    hTrans.comp_diffeomorph_linear_model (D₁.trans Dm) (EuclideanSpace.equiv (Fin 6) ℝ)
  obtain ⟨D⟩ := exists_level_diffeomorph_of_transverse_indexTwoThree_connection
    F hF G hT₀ hpA haQ hUpperQ hx hC hCritBand hPos' hxP hxQ hUniqueOrbit hMid hMK hMPos
    (P.symm.trans Kp) Kq hKp' hKpi' hKq hKqi hKp₀' hKq₀ hKpF' hKqF
    (P '' U₁) Uq hUp hUq hpUp hqUq hUpK hUqK hPMatch' hQMatch
    C₀ C₁ B e' j' (Dm.contMDiff.comp (D₁.contMDiff.comp he))
    (Dm.contMDiff.comp (D₁.contMDiff.comp hj))
    (Dm.toHomeomorph.isClosedEmbedding.comp (D₁.toHomeomorph.isClosedEmbedding.comp hE))
    (Dm.toHomeomorph.isClosedEmbedding.comp (D₁.toHomeomorph.isClosedEmbedding.comp hJ))
    hBack' hForward' v w (congrArg (Dm ∘ D₁) hMeet) hTrans'
  obtain ⟨Dstart⟩ := hD₀
  obtain ⟨Dend⟩ := hD₁
  exact ⟨((D₀.trans Dstart).trans D).trans Dend.symm⟩

end

end Uniruledness.AbelianCover
