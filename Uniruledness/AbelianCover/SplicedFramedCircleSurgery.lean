import Uniruledness.AbelianCover.FramedCircleSurgeryMarkedMorseTrace
import Uniruledness.AbelianCover.SplicedSingleMorseTrace

/-! A prescribed framed circle surgery can be appended to a
retained Morse band at a marked regular level. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ
private abbrev S (n : ℕ) := J (Fin (n + 3) → ℝ)
private abbrev L (n : ℕ) := J (Fin (n + 2) → ℝ)
private abbrev E (n : ℕ) := J (Euc (n + 2))
private abbrev OutsideModel (n : ℕ) := ℝ × Euc (n + 2)

variable {M P : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [TopologicalSpace P] [T2Space P] [SigmaCompactSpace P] {n : ℕ}
  [ChartedSpace (Euc (n + 2)) M] [IsManifold (E n) ∞ M]
  [ChartedSpace (Fin (n + 3) → ℝ) P] [IsManifold (S n) ∞ P]

set_option maxHeartbeats 29500000 in
set_option synthInstance.maxHeartbeats 1300000 in
/-- Append the trace of a specified framed circle surgery to a retained
Morse band. The old lower level, new critical coordinates and prescribed
surgery at the outgoing level occur in the same smooth height function. -/
theorem exists_spliced_framedCircleSurgery_morseBand
    (hn : 2 ≤ n) (f : P → ℝ) (hf : ContMDiff (S n) R ∞ f)
    {t₀ a δ : ℝ} (hδ : 0 < δ) (hStep : t₀ ≤ a - δ)
    (hK : IsCompact (f ⁻¹' Icc t₀ (a + δ)))
    (hRf : ∀ x, f x ∈ Icc (a - δ) (a + δ) → mfderiv (S n) R f x ≠ 0)
    (hR₀ : ∀ x, f x = t₀ → mfderiv (S n) R f x ≠ 0)
    (hDf : InjOn f {x | f x ∈ Icc t₀ a ∧ mfderiv (S n) R f x = 0})
    (hMf : ∀ x, f x ∈ Icc t₀ a → mfderiv (S n) R f x = 0 →
      HasPSCMorseChart (I := Fin (n + 3)) f x (n + 2))
    (A₀ : RegularLevelAtlas (I := Fin (n + 3)) f t₀ (n + 2))
    (A : RegularLevelAtlas (I := Fin (n + 3)) f a (n + 2))
    (x₀ : {x // f x = a})
    (T : FramedInteriorCircleTube (E n) M (n + 1)) (q : sphere (0 : Euc (n + 1)) 1)
    {τ r s : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hrs : r < s) (hs : s < T.radius)
    (ρ : M → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ s → ρ (T.tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio s = T.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) s))
    (e : OpenPartialHomeomorph (⟨{x | r < ρ x}, isOpen_lt continuous_const hρ⟩ : Opens M)
      (circleSurgeryCap n s))
    (hES : e.source = {x | ρ x.val < s}) (hET : e.target = {y | r < ‖y.val.1‖})
    (hGraph : ∀ x y, x ∈ e.source ∧ e x = y ↔ FramedCircleAnnulusRel T r s x.val y.val) :
    letI := circleSurgeryCapEuclideanChartedSpace n s
    ∀ (he : ContMDiffOn (E n) (E n) ∞ e e.source)
      (hei : ContMDiffOn (E n) (E n) ∞ e.symm e.target),
      letI := openOverlapChartedSpace (E := Euc (n + 2)) e
      letI := A.chartedSpace
      letI := A₀.chartedSpace
      ∀ D : {x // f x = a} ≃ₘ^∞⟮L n, E n⟯ M,
        let c := a - (-τ)
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ a + ε < c ∧
          let U := heightBandLowerOpen f hf.continuous (a + ε)
          ∃ (W : Type) (tW : TopologicalSpace W),
            letI := tW
            ∃ cW : ChartedSpace (Fin (n + 3) → ℝ) W,
              letI := cW
              ∃ mW : IsManifold (S n) ∞ W,
                letI := mW
                T2Space W ∧ SigmaCompactSpace W ∧
                ∃ (F : W → ℝ) (i : U → W) (p : W),
                  ContMDiff (S n) R ∞ F ∧
                  IsLocalDiffeomorph (S n) (S n) ∞ i ∧ Injective i ∧ (∀ x, F (i x) = f x.val) ∧
                  IsCompact (F ⁻¹' Icc t₀ (c + τ)) ∧
                  F p = c ∧
                  {z | mfderiv (S n) R F z = 0} = i '' {x | mfderiv (S n) R f x.val = 0} ∪ {p} ∧
                  InjOn F {z | F z ∈ Icc t₀ (c + τ) ∧ mfderiv (S n) R F z = 0} ∧
                  (∀ z, F z ∈ Icc t₀ (c + τ) → mfderiv (S n) R F z = 0 →
                    HasPSCMorseChart (I := Fin (n + 3)) F z (n + 2)) ∧
                  (∃ Q : OpenPartialHomeomorph W (Euc 2 × Euc (n + 1)),
                    p ∈ Q.source ∧ Q p = 0 ∧
                    ContMDiffOn (S n) (J (Euc 2 × Euc (n + 1))) ∞ Q Q.source ∧
                    ContMDiffOn (J (Euc 2 × Euc (n + 1))) (S n) ∞ Q.symm Q.target ∧
                    ∀ z ∈ Q.source, F z = c + quadraticMorseFunction (Q z)) ∧
                  ∃ (B₀ : RegularLevelAtlas (I := Fin (n + 3)) F t₀ (n + 2))
                    (B₁ : RegularLevelAtlas (I := Fin (n + 3)) F (c + τ) (n + 2)),
                    letI := B₀.chartedSpace
                    letI := B₁.chartedSpace
                    ∃ (D₀ : {x // f x = t₀} ≃ₘ^∞⟮L n, L n⟯ {z // F z = t₀})
                      (_D₁ : OpenOverlapGlue e ≃ₘ^∞⟮E n, L n⟯ {z // F z = c + τ}),
                      ∀ x, ∃ x' : U, x'.val = x.val ∧ (D₀ x).val = i x' := by
  let := circleSurgeryCapEuclideanChartedSpace n s
  intro he hei
  let := openOverlapChartedSpace (E := Euc (n + 2)) e
  let := A.chartedSpace
  let := A₀.chartedSpace
  intro D c
  let U₀ : Opens M := ⟨{x | r < ρ x}, isOpen_lt continuous_const hρ⟩
  let : ChartedSpace (OutsideModel n) (ℝ × U₀) := productSelfChartedSpace
  let : IsManifold (J (OutsideModel n)) ∞ (ℝ × U₀) := by
    rw [show J (OutsideModel n) = (J ℝ).prod (J (Euc (n + 2))) from modelWithCornersSelf_prod]
    exact IsManifold.prod ℝ U₀
  let Y := circleSurgeryTraceHandle n (-(τ + r ^ 2)) (τ + r ^ 2) (τ + 2 * s ^ 2)
  let : ChartedSpace (OutsideModel n) Y := realLinearChartedSpace (circleSurgeryTraceHandleCoordinates n)
  let : IsManifold (J (OutsideModel n)) ∞ Y :=
    realLinearChartedSpace_isManifold (M := Y) (n := ∞) (circleSurgeryTraceHandleCoordinates n)
  obtain ⟨G, hG, hGi, hHaus, y₀, g, _, _, _, _, _, hCompact, ht₀, ht₁, _, _, _, _, _, _,
    hSigma, hg, hCenter, hCrit, hQuadratic, hPSC, C₀, C₁, E₀, E₁, _, _⟩ :=
    exists_framedCircleSurgery_marked_morseTrace T q hτ hr hrs hs ρ hρ hRadius hBelow e hES hET hGraph he hei
  let N := OpenOverlapGlue G
  let := openOverlapChartedSpace (E := OutsideModel n) G
  let := openOverlapGlue_isManifold G hG hGi
  let := realLinearChartedSpace (M := N) (circleSurgeryTraceRealCoordinates n)
  let := realLinearChartedSpace_isManifold (M := N) (n := ∞) (circleSurgeryTraceRealCoordinates n)
  let : T2Space N := hHaus
  let : SigmaCompactSpace N := hSigma
  let := C₀.chartedSpace
  let := C₁.chartedSpace
  let p₀ := openOverlapGlueInr G y₀
  have hCrit' (y : N) : mfderiv (S n) R g y = 0 ↔ y = p₀ := by
    change y ∈ {z | mfderiv (S n) R g z = 0} ↔ _
    rw [hCrit, mem_singleton_iff]
  have hb : -τ < g p₀ := hCenter.symm ▸ neg_lt_zero.mpr hτ
  have ht : g p₀ < τ := hCenter.symm ▸ hτ
  obtain ⟨ε, hε, hεδ, hεP, G', hG', hGi', hHaus', hSigma', _, F, hF, hLeft, hRight, hBand, hCritF,
    hDist, hMorse, B₀, B₁, D₀, D₁, hD₀, _⟩ :=
    exists_spliced_singleMorseTrace f g hf hg hδ hStep hK hRf hR₀ p₀ ht₀.1 hb ht ht₁.2 hCrit' hCompact
      (by simp : Fintype.card (Fin (n + 3)) = (n + 2) + 1) hDf hMf (hPSC hn)
      A₀ A C₀ C₁ x₀ (D.trans E₀)
  let W := OpenOverlapGlue G'
  let wT : TopologicalSpace W := inferInstance
  let wC := openOverlapChartedSpace (E := Fin (n + 3) → ℝ) G'
  let := wC
  let wM := openOverlapGlue_isManifold G' hG' hGi'
  let := wM
  let := B₀.chartedSpace
  let := B₁.chartedSpace
  let V := heightBandUpperOpen (fun y => c + g y) (contMDiff_const.add hg).continuous (a - ε)
  have hP : p₀ ∈ V := by
    change a - ε < c + g p₀
    linarith
  let p₁ : V := ⟨p₀, hP⟩
  let p := openOverlapGlueInr G' p₁
  obtain ⟨hi, hj⟩ := openOverlapGlue_isLocalDiffeomorph_inclusions G' hG' hGi'
  have hHeight : F p = c := by
    change F (openOverlapGlueInr G' p₁) = c
    rw [hRight]
    change c + g p₀ = c
    rw [hCenter, add_zero]
  have hCritOne : openOverlapGlueInr G' '' {y : V | y.val = p₀} = {p} := by
    have hSet : {y : V | y.val = p₀} = {p₁} :=
      Set.ext (fun _ => ⟨fun hy => mem_singleton_iff.mpr (Subtype.ext hy),
        fun hy => congrArg (fun y : V => y.val) (mem_singleton_iff.mp hy)⟩)
    rw [hSet, image_singleton]
  obtain ⟨Q, hpQ, hQ₀, hQ, hQi, hQEq⟩ := hQuadratic
  obtain ⟨Q', hpQ', hQ₀', hQ', hQi', hQEq'⟩ :=
    exists_quadraticMorseChart_of_openPiece V p₁ (openOverlapGlueInr G') hj hRight Q hpQ hQ₀ hQ hQi hQEq
  refine ⟨ε, hε, hεδ, hεP.trans_eq (by rw [hCenter, add_zero]), W, wT, wC, wM, hHaus', hSigma',
    F, openOverlapGlueInl G', p, hF, hi, (openOverlapGlueInl_isOpenEmbedding G').injective, hLeft,
    hBand, hHeight, hCritF.trans ?_, hDist, hMorse, ⟨Q', hpQ', hQ₀', hQ', hQi', ?_⟩,
    B₀, B₁, D₀, E₁.trans D₁, hD₀⟩
  · rw [hCritOne]
  · intro z hz
    rw [← hHeight]
    exact hQEq' z hz

end

end Uniruledness.AbelianCover
