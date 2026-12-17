import Uniruledness.AbelianCover.FramedCircleSurgeryNativeTraceFlow
import Uniruledness.AbelianCover.HeightSpliceWithFlow

import Uniruledness.AbelianCover.SplicedUniqueConnectingOrbit
import Uniruledness.AbelianCover.MorseHeightTranslation
import Uniruledness.AbelianCover.GluedHeightOuterLevels
import Uniruledness.AbelianCover.QuadraticMorseChartOpenPiece
import Uniruledness.AbelianCover.MorseGradientUnderOpenChart

/-! A native framed surgery trace can be joined to a retained
Morse flow without losing its attaching-circle intersection. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ
private abbrev S (n : ℕ) := J (Fin (n + 3) → ℝ)
private abbrev L (n : ℕ) := J (Fin (n + 2) → ℝ)
private abbrev E (n : ℕ) := J (Euc (n + 2))

variable {M P C : Type} [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace C]
  [T2Space P] [SigmaCompactSpace P] {n : ℕ}
  [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) C]
  [ChartedSpace (Fin (n + 3) → ℝ) P] [IsManifold (S n) ∞ P]

set_option maxHeartbeats 28500000 in
set_option synthInstance.maxHeartbeats 1300000 in
/-- If the retained backward limiting set meets the specified attaching
circle once, splicing its native trace gives exactly one connecting orbit.
The original lower level and the prescribed surgery level are retained. -/
theorem exists_framedCircleSurgery_unique_connection_of_native_trace
    (f : P → ℝ) (hf : ContMDiff (S n) R ∞ f)
    (A : CompactGradientLikeFlow (D := Fin (n + 3) → ℝ) f)
    {t₀ a δ τ r : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hr : 0 < r)
    (hK : IsCompact (f ⁻¹' Icc t₀ (a + δ)))
    (hRf : ∀ x, f x ∈ Icc (a - δ) (a + δ) → (0 : ℝ) < mfderiv (S n) R f x (A.field x))
    (hR₀ : ∀ x, f x = t₀ → mfderiv (S n) R f x ≠ 0)
    (p : P) (hp : f p ∈ Ioo t₀ a)
    (A₀ : RegularLevelAtlas (I := Fin (n + 3)) f t₀ (n + 2))
    (Am : RegularLevelAtlas (I := Fin (n + 3)) f a (n + 2))
    (x₀ : {x // f x = a}) (attach : Circle → M)
    (hTrace : HasFramedCircleSurgeryNativeTraceFlow (n := n) τ r attach C) :
    letI := Am.chartedSpace
    letI := A₀.chartedSpace
    ∀ (D : {x // f x = a} ≃ₘ^∞⟮L n, E n⟯ M),
      (∃! z : Circle, Tendsto (fun t => A.flow ((D.symm (attach z)).val, t)) atBot (𝓝 p)) →
      ∃ (W : Type) (tW : TopologicalSpace W),
        letI := tW
        ∃ cW : ChartedSpace (Fin (n + 3) → ℝ) W,
          letI := cW
          ∃ mW : IsManifold (S n) ∞ W,
            letI := mW
            T2Space W ∧ SigmaCompactSpace W ∧
            ∃ (F : W → ℝ) (P₀ : OpenPartialHomeomorph P W) (q : W)
              (H : CompactGradientLikeFlow (D := Fin (n + 3) → ℝ) F),
              ContMDiff (S n) R ∞ F ∧ p ∈ P₀.source ∧ F (P₀ p) = f p ∧ F q = a - (-τ) ∧
              ContMDiffOn (S n) (S n) ∞ P₀ P₀.source ∧
              ContMDiffOn (S n) (S n) ∞ P₀.symm P₀.target ∧
              P₀.source ⊆ f ⁻¹' Iio (a + δ) ∧ (∀ x ∈ P₀.source, F (P₀ x) = f x) ∧
              {z | mfderiv (S n) R F z = 0} =
                P₀ '' {x | x ∈ P₀.source ∧ mfderiv (S n) R f x = 0} ∪ {q} ∧
              IsCompact (F ⁻¹' Icc t₀ (a - (-τ) + τ)) ∧
              HasPSCMorseChart (I := Fin (n + 3)) F q (n + 2) ∧
              (∃ K : OpenPartialHomeomorph W (Euc 2 × Euc (n + 1)),
                q ∈ K.source ∧ K q = 0 ∧
                ContMDiffOn (S n) (J (Euc 2 × Euc (n + 1))) ∞ K K.source ∧
                ContMDiffOn (J (Euc 2 × Euc (n + 1))) (S n) ∞ K.symm K.target ∧
                ∀ z ∈ K.source, F z = F q + quadraticMorseFunction (K z)) ∧
              (∃ z : W, F z = a ∧
                Tendsto (fun t => H.flow (z, t)) atBot (𝓝 (P₀ p)) ∧
                Tendsto (fun t => H.flow (z, t)) atTop (𝓝 q) ∧
                ∀ y, Tendsto (fun t => H.flow (y, t)) atBot (𝓝 (P₀ p)) →
                  Tendsto (fun t => H.flow (y, t)) atTop (𝓝 q) → ∃ s : ℝ, H.flow (y, s) = z) ∧
              (∃ b : ℝ, f p < b ∧ ∀ x ∈ P₀.source, f x < b →
                H.field (P₀ x) = openChartPushforwardField P₀ A.field (P₀ x)) ∧
              (∃ K : OpenPartialHomeomorph W (ℂ × Euc (n + 1)),
                ContMDiffOn (S n) (J (ℂ × Euc (n + 1))) ∞ K K.source ∧
                ContMDiffOn (J (ℂ × Euc (n + 1))) (S n) ∞ K.symm K.target ∧ K q = 0 ∧
                (∀ z ∈ K.source, F z = F q + quadraticMorseFunction (K z)) ∧
                ∃ U : Set W, IsOpen U ∧ q ∈ U ∧ U ⊆ K.source ∧
                  ∀ z ∈ U, H.field z = morseChartGradientField K z) ∧
              ((∀ x, f x ∈ Icc t₀ a → x ≠ p → (0 : ℝ) < mfderiv (S n) R f x (A.field x)) →
                ∃ ξ > 0, ∀ z, F z ∈ Icc (F (P₀ p) - ξ) (F q + ξ) →
                  z ≠ P₀ p → z ≠ q → (0 : ℝ) < mfderiv (S n) R F z (H.field z)) ∧
              (∃ lₘ uₘ : ℝ, a ∈ Ioo lₘ uₘ ∧ IsCompact (F ⁻¹' Icc lₘ uₘ) ∧
                ∀ z, F z ∈ Icc lₘ uₘ → (0 : ℝ) < mfderiv (S n) R F z (H.field z)) ∧
              (∃ Bₘ : RegularLevelAtlas (I := Fin (n + 3)) F a (n + 2),
                letI := Bₘ.chartedSpace
                ∃ J : {x // f x = a} ≃ₘ^∞⟮L n, L n⟯ {z // F z = a},
                  (∀ x, (J x).val = P₀ x.val) ∧
                  (∀ x, Tendsto (fun t => H.flow ((J x).val, t)) atBot (𝓝 (P₀ p)) ↔
                    Tendsto (fun t => A.flow (x.val, t)) atBot (𝓝 p)) ∧
                  ∀ x, Tendsto (fun t => H.flow ((J x).val, t)) atTop (𝓝 q) ↔
                    D x ∈ range attach) ∧
              ∃ (B₀ : RegularLevelAtlas (I := Fin (n + 3)) F t₀ (n + 2))
                (B₁ : RegularLevelAtlas (I := Fin (n + 3)) F (a - (-τ) + τ) (n + 2)),
                letI := B₀.chartedSpace
                letI := B₁.chartedSpace
                Nonempty ({x // f x = t₀} ≃ₘ^∞⟮L n, L n⟯ {z // F z = t₀}) ∧
                Nonempty (C ≃ₘ^∞⟮E n, L n⟯ {z // F z = a - (-τ) + τ}) := by
  let := Am.chartedSpace
  let := A₀.chartedSpace
  intro D hSingle
  unfold HasFramedCircleSurgeryNativeTraceFlow at hTrace
  obtain ⟨N, tN, cN, mN, hN, hSigmaN, g, q, hg, hqHeight, hGcrit, hGchart, hGq, hGcompact,
    L₀, L₁, E₀, E₁, lo, hi, B, hlo, hhi, hGB, hModelQ, hStable⟩ := hTrace
  let := tN
  let := cN
  let := mN
  let : T2Space N := hN
  let : SigmaCompactSpace N := hSigmaN
  let := L₀.chartedSpace
  let := L₁.chartedSpace
  let k := a - (-τ)
  let g' (y : N) := k + g y
  let B' := B.translateHeight hg k
  obtain ⟨hg', hDer, hShiftBand, hShiftChart⟩ := heightTranslation_data hg k
  have hk : k + -τ = a := sub_add_cancel _ _
  have hQHeight : g' q = k := by change k + g q = k; rw [hqHeight, add_zero]
  have hCrit' (y : N) : mfderiv (S n) R g' y = 0 ↔ y = q := by
    rw [hDer]
    change y ∈ {z | mfderiv (S n) R g z = 0} ↔ y = q
    rw [hGcrit, mem_singleton_iff]
  have hReg₀ (y : N) (hy : g y = -τ) : mfderiv (S n) R g y ≠ 0 := by
    intro h
    have hpY : y = q := (hCrit' y).mp ((hDer y).trans h)
    rw [hpY, hqHeight] at hy
    linarith
  have hReg₁ (y : N) (hy : g y = τ) : mfderiv (S n) R g y ≠ 0 := by
    intro h
    have hpY : y = q := (hCrit' y).mp ((hDer y).trans h)
    rw [hpY, hqHeight] at hy
    linarith
  have hDim : Fintype.card (Fin (n + 3)) = (n + 2) + 1 := by simp
  obtain ⟨L₀', J₀, hJ₀⟩ := exists_regularLevel_heightTranslation hg k (s := a) hk L₀ hDim hReg₀
  obtain ⟨L₁', J₁, _⟩ := exists_regularLevel_heightTranslation hg k rfl L₁ hDim hReg₁
  let := L₀'.chartedSpace
  let := L₁'.chartedSpace
  let Δ := (D.trans E₀).trans J₀
  let ε := min δ (min ((-τ - lo) / 2) (min (τ / 2) (min (r ^ 2 / 2) ((a - f p) / 2))))
  have hε : 0 < ε := lt_min hδ (lt_min (by linarith) (lt_min (half_pos hτ)
    (lt_min (half_pos (sq_pos_of_pos hr)) (half_pos (sub_pos.mpr hp.2)))))
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεL : ε ≤ (-τ - lo) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεT : ε ≤ τ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεR : ε ≤ r ^ 2 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεP : ε ≤ (a - f p) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let l := a - ε
  let u := a + ε
  let b := a - ε / 2
  let c := a + ε / 2
  have hl : l < b := by dsimp [l, b]; linarith
  have hba : b < a := by dsimp [b]; linarith
  have hac : a < c := by dsimp [c]; linarith
  have hu : c < u := by dsimp [c, u]; linarith
  have hpB : f p < b := by dsimp [b]; linarith [hp.2]
  have hqC : c < g' q := by dsimp [c]; rw [hQHeight]; dsimp [k]; linarith
  have hK' : IsCompact (f ⁻¹' Icc l u) :=
    hK.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
      (preimage_mono (Icc_subset_Icc (by dsimp [l]; linarith [hp.1, hp.2]) (by dsimp [u]; linarith)))
  have hG' : IsCompact (g' ⁻¹' Icc l u) := by
    rw [hShiftBand]
    exact hGcompact _ _ (by dsimp [l, k]; linarith [sq_pos_of_pos hr]) (by dsimp [u, k]; linarith)
  have hRf' (x : P) (hx : f x ∈ Icc l u) : (0 : ℝ) < mfderiv (S n) R f x (A.field x) :=
    hRf x (Icc_subset_Icc (by dsimp [l]; linarith) (by dsimp [u]; linarith) hx)
  have hRg' (y : N) (hy : g' y ∈ Icc l u) : (0 : ℝ) < mfderiv (S n) R g' y (B'.field y) := by
    have hN : g y ∈ Icc lo hi := by
      have hy₀ : l ≤ k + g y := hy.1
      have hy₁ : k + g y ≤ u := hy.2
      dsimp [l, u, k] at hy₀ hy₁
      exact ⟨by linarith, by linarith⟩
    have hP' : g y < 0 := by
      have hy₁ : k + g y ≤ u := hy.2
      dsimp [u, k] at hy₁
      linarith
    have hy' : y ≠ q := fun h => by rw [h, hqHeight] at hP'; exact (lt_irrefl _) hP'
    rw [hDer]
    exact hGB y hN (fun h => hy' ((hCrit' y).mp ((hDer y).trans h)))
  obtain ⟨W, tW, cW, mW, hHaus, hSigma, F, P₀, Q, hF, hP, hPi, hQ, hQi, hPS, hPT, hQS, hQT,
    hPf, hQg, _, hCritF, hCompact, H, hLeft, hRight, hSlope, hBack, hForward⟩ :=
    exists_heightSplice_with_specified_flows f g' hf hg' A B' hl hba hac hu
      Am L₀' hK' hG' hRf' hRg' x₀ Δ
  let := tW
  let := cW
  let := mW
  let p' := P₀ p
  let q' := Q q
  have hpS : p ∈ P₀.source := hPS.symm ▸ (show p ∈ f ⁻¹' Iio u from hp.2.trans (hac.trans hu))
  have hqS : q ∈ Q.source := hQS.symm ▸ (show q ∈ g' ⁻¹' Ioi l from (hl.trans (hba.trans hac)).trans hqC)
  have hBound : P₀.source ⊆ f ⁻¹' Iio (a + δ) := by
    rw [hPS]
    exact preimage_mono (Iio_subset_Iio (by dsimp [u]; linarith))
  have hCritQ : Q '' {y | y ∈ Q.source ∧ mfderiv (S n) R g' y = 0} = {q'} := by
    have hSet : {y | y ∈ Q.source ∧ mfderiv (S n) R g' y = 0} = {q} := by
      ext y
      exact ⟨fun hy => mem_singleton_iff.mpr ((hCrit' y).mp hy.2),
        fun hy => (mem_singleton_iff.mp hy).symm ▸ ⟨hqS, (hCrit' q).mpr rfl⟩⟩
    rw [hSet, image_singleton]
  rw [hCritQ] at hCritF
  have hp'F : F p' = f p := hPf p hpS
  have hq'F : F q' = k := (hQg q hqS).trans hQHeight
  have hSource (x : {x // f x = a}) : x.val ∈ P₀.source :=
    hPS.symm ▸ (show x.val ∈ f ⁻¹' Iio u from x.property.trans_lt (hac.trans hu))
  have hTarget : F ⁻¹' {a} ⊆ P₀.target := fun y hy =>
    hPT.symm ▸ (show y ∈ F ⁻¹' Iio u from (mem_singleton_iff.mp hy : F y = a).trans_lt (hac.trans hu))
  have hFw (x : {x // f x = a}) :
      Tendsto (fun t => H.flow (P₀ x.val, t)) atTop (𝓝 q') ↔
        Tendsto (fun t => B.flow ((E₀ (D x)).val, t)) atTop (𝓝 q) := by
    have h := hForward q hqC x
    change _ ↔ Tendsto (fun t => B.flow ((J₀ (E₀ (D x))).val, t)) atTop (𝓝 q) at h
    rwa [hJ₀] at h
  have hMeet : ∃! x : {x // f x = a},
      Tendsto (fun t => A.flow (x.val, t)) atBot (𝓝 p) ∧
        Tendsto (fun t => B.flow ((E₀ (D x)).val, t)) atTop (𝓝 q) := by
    obtain ⟨z, hz, hUnique⟩ := hSingle
    let x := D.symm (attach z)
    refine ⟨x, ⟨hz, ?_⟩, ?_⟩
    · exact (hStable (E₀ (D x))).mpr ⟨z, congrArg E₀ (D.apply_symm_apply _).symm⟩
    · intro y hy
      obtain ⟨w, hw⟩ := (hStable (E₀ (D y))).mp hy.2
      have hy' : y = D.symm (attach w) := by
        have h := E₀.injective hw
        exact (D.symm_apply_apply y).symm.trans (congrArg D.symm h.symm)
      have hW : w = z := hUnique w (by
        change Tendsto (fun t => A.flow ((D.symm (attach w)).val, t)) atBot (𝓝 p)
        rw [← hy']
        exact hy.1)
      exact hy'.trans (congrArg (D.symm ∘ attach) hW)
  have hConn := exists_unique_spliced_connecting_orbit_of_marked_intersection hF.continuous A B H P₀
    (fun x => (E₀ (D x)).val) hSource hTarget hPf p q p' q'
    (hp'F.symm ▸ hp.2) ((hQg q hqS).symm ▸ (hac.trans hqC)) (hBack p hpB) hFw hMeet
  let U := heightBandUpperOpen g' hg'.continuous l
  have hUQ : (U : Set N) ⊆ Q.source := fun _ h => hQS.symm ▸ h
  have hLocal := isLocalDiffeomorph_openPartialHomeomorph_on_opens Q hQ hQi U hUQ
  have hqU : q ∈ g' ⁻¹' Ioi l := hQS ▸ hqS
  have hChartQ : HasPSCMorseChart (I := Fin (n + 3)) F q' (n + 2) :=
    HasPSCMorseChart.of_openPiece U ⟨q, hqU⟩ (fun y : U => Q y.val) hLocal
      (fun y => (hQg y.val (hUQ y.property)).trans (zero_add _).symm) (hShiftChart q _ hGchart)
  obtain ⟨K, hqK, hK₀, hKS, hKi, hKQ⟩ := hGq
  obtain ⟨K', hKp, hK₀', hKs', hKi', hKQ'⟩ :=
    exists_quadraticMorseChart_of_openPiece U ⟨q, hqU⟩ (fun y : U => Q y.val) hLocal
      (fun y => hQg y.val (hUQ y.property)) K hqK hK₀ hKS hKi
      (fun y hy => (hKQ y hy).trans (by rw [hqHeight, zero_add]))
  have hLeftModel : ∃ b : ℝ, f p < b ∧ ∀ x ∈ P₀.source, f x < b →
      H.field (P₀ x) = openChartPushforwardField P₀ A.field (P₀ x) :=
    ⟨b, hpB, fun x hx hxL => hLeft _ ((hPf x hx).trans_le hxL.le)⟩
  obtain ⟨Dq, hDq, hDqi, hDq₀, hDqg, Uq, hUq, hqUq, hUqD, hQMatch⟩ := hModelQ
  let Vq := Uq ∩ g' ⁻¹' Ioi c
  have hVq : IsOpen Vq := hUq.inter (isOpen_Ioi.preimage hg'.continuous)
  have hqV : q ∈ Vq := ⟨hqUq, hqC⟩
  have hVQ : Vq ⊆ Q.source := fun y hy => hQS.symm ▸ (show g' y ∈ Ioi l from
    (hl.trans (hba.trans hac)).trans hy.2)
  have hVmatch (y : N) (hy : y ∈ Vq) : H.field (Q y) =
      openChartPushforwardField Q (morseChartGradientField (F := Fin (n + 3) → ℝ) Dq) (Q y) := by
    have hyR : c ≤ F (Q y) := hy.2.le.trans_eq (hQg y (hVQ hy)).symm
    rw [hRight _ hyR, openChartPushforwardField_apply_source Q B'.field (hVQ hy),
      openChartPushforwardField_apply_source Q (morseChartGradientField (F := Fin (n + 3) → ℝ) Dq) (hVQ hy)]
    exact congrArg (mfderiv (S n) (S n) Q y) (hQMatch y hy.1)
  have hQmodel := transported_quadraticMorseChart_matching_field g' F Q Dq hQ hQi hDq hDqi hDq₀
    (fun y hy => (hQg y hy).trans (zero_add _).symm)
    (fun y hy => by change k + g y = g' q + _; rw [hDqg y hy, hQHeight])
    H.field hVq hqV hVQ (inter_subset_left.trans hUqD) hVmatch
  obtain ⟨hQModel, hQModelInv, hQModel₀, hQModelHeight, hQU, hQq, hQUS, hQUModel⟩ := hQmodel
  have hWide (hA : ∀ x, f x ∈ Icc t₀ a → x ≠ p → (0 : ℝ) < mfderiv (S n) R f x (A.field x)) :
      ∃ ξ > 0, ∀ z, F z ∈ Icc (F p' - ξ) (F q' + ξ) → z ≠ p' → z ≠ q' →
        (0 : ℝ) < mfderiv (S n) R F z (H.field z) := by
    let ξ := min (f p - t₀) hi / 2
    have hξ : 0 < ξ := half_pos (lt_min (sub_pos.mpr hp.1) hhi)
    have hξL : ξ ≤ f p - t₀ := (half_le_self (lt_min (sub_pos.mpr hp.1) hhi).le).trans (min_le_left _ _)
    have hξR : ξ ≤ hi := (half_le_self (lt_min (sub_pos.mpr hp.1) hhi).le).trans (min_le_right _ _)
    refine ⟨ξ, hξ, ?_⟩
    intro z hz hzp hzq
    by_cases hZL : F z ≤ b
    · have hzT : z ∈ P₀.target := hPT.symm ▸ (show z ∈ F ⁻¹' Iio u from hZL.trans_lt
        (hba.trans (hac.trans hu)))
      have hzS := P₀.map_target hzT
      have hzRet : f (P₀.symm z) = F z := (hPf _ hzS).symm.trans (congrArg F (P₀.right_inv hzT))
      have hSlopeLeft := openChartPushforwardField_heightSlope P₀ hP hF hPf A.field hzS
      rw [P₀.right_inv hzT] at hSlopeLeft
      rw [hLeft z hZL, hSlopeLeft]
      apply hA
      · rw [hzRet]
        exact ⟨(by rw [hp'F] at hz; linarith [hz.1]), hZL.trans hba.le⟩
      · intro he
        exact hzp ((P₀.right_inv hzT).symm.trans (congrArg P₀ he))
    · by_cases hZR : c ≤ F z
      · have hzT : z ∈ Q.target := hQT.symm ▸ (show z ∈ F ⁻¹' Ioi l from
          (hl.trans (hba.trans hac)).trans_le hZR)
        have hzS := Q.map_target hzT
        have hzRet : g' (Q.symm z) = F z := (hQg _ hzS).symm.trans (congrArg F (Q.right_inv hzT))
        have hSlopeRight := openChartPushforwardField_heightSlope Q hQ hF hQg B'.field hzS
        rw [Q.right_inv hzT] at hSlopeRight
        rw [hRight z hZR, hSlopeRight, hDer]
        apply hGB
        · change k + g (Q.symm z) = F z at hzRet
          rw [hq'F] at hz
          exact ⟨by dsimp [c, k] at hZR hzRet; linarith, by linarith [hz.2]⟩
        · intro hCrit
          have he := (hCrit' (Q.symm z)).mp ((hDer _).trans hCrit)
          exact hzq ((Q.right_inv hzT).symm.trans (congrArg Q he))
      · exact (hSlope z ⟨hl.trans (lt_of_not_ge hZL), (lt_of_not_ge hZR).trans hu⟩).1
  have hTopU : u < k + τ := by dsimp [u, k]; linarith
  have hComp : IsCompact (F ⁻¹' Icc t₀ (k + τ)) := by
    apply hCompact
    · rw [min_eq_right ((hac.trans hu).trans hTopU).le]
      exact hK.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
        (preimage_mono (Icc_subset_Icc le_rfl (by linarith)))
    · rw [max_eq_right (hp.1.trans hp.2).le, hShiftBand, add_sub_cancel_left, show a - k = -τ by dsimp [k]; ring]
      exact hGcompact _ _ (by linarith [sq_pos_of_pos hr]) (by linarith [sq_pos_of_pos hr])
  let U₀ := heightBandLowerOpen f hf.continuous u
  have hU₀P : (U₀ : Set P) ⊆ P₀.source := fun _ h => hPS.symm ▸ h
  have hLocal₀ := isLocalDiffeomorph_openPartialHomeomorph_on_opens P₀ hP hPi U₀ hU₀P
  have hCov₀ (z : W) (hz : F z = t₀) : z ∈ range (fun y : U₀ => P₀ y.val) := by
    have hzt : z ∈ P₀.target := hPT.symm ▸ (show z ∈ F ⁻¹' Iio u from hz.trans_lt
      (hp.1.trans (hp.2.trans (hac.trans hu))))
    have hx : P₀.symm z ∈ f ⁻¹' Iio u := hPS ▸ P₀.map_target hzt
    exact ⟨⟨P₀.symm z, hx⟩, P₀.right_inv hzt⟩
  have hCov₁ (z : W) (hz : F z = k + τ) : z ∈ range (fun y : U => Q y.val) := by
    have hzt : z ∈ Q.target := hQT.symm ▸ (show z ∈ F ⁻¹' Ioi l from
      (hl.trans (hba.trans (hac.trans (hu.trans hTopU)))).trans_eq hz.symm)
    have hy : Q.symm z ∈ g' ⁻¹' Ioi l := hQS ▸ Q.map_target hzt
    exact ⟨⟨Q.symm z, hy⟩, Q.right_inv hzt⟩
  have hSlopeBand : ∃ lₘ uₘ : ℝ, a ∈ Ioo lₘ uₘ ∧ IsCompact (F ⁻¹' Icc lₘ uₘ) ∧
      ∀ z, F z ∈ Icc lₘ uₘ → (0 : ℝ) < mfderiv (S n) R F z (H.field z) := by
    refine ⟨b, c, ⟨hba, hac⟩, hComp.of_isClosed_subset (isClosed_Icc.preimage hF.continuous) ?_, ?_⟩
    · exact preimage_mono (Icc_subset_Icc (hp.1.trans hpB).le (hu.trans hTopU).le)
    · intro z hz
      exact (hSlope z ⟨hl.trans_le hz.1, hz.2.trans_lt hu⟩).1
  have hCovₘ (z : W) (hz : F z = a) : z ∈ range (fun y : U₀ => P₀ y.val) := by
    have hzt := hTarget (show z ∈ F ⁻¹' {a} from hz)
    have hzs : P₀.symm z ∈ f ⁻¹' Iio u := hPS ▸ P₀.map_target hzt
    exact ⟨⟨P₀.symm z, hzs⟩, P₀.right_inv hzt⟩
  obtain ⟨Bₘ, Dₘ, hDₘ⟩ := exists_regularLevelDiffeomorph_from_open_piece hDim hf hF Am U₀ _
    hLocal₀ (fun x y he => Subtype.ext (P₀.injOn (hU₀P x.property) (hU₀P y.property) he))
    (fun y => hPf y.val (hU₀P y.property)) (fun x hx hc => (hRf x
      (hx.symm ▸ ⟨sub_le_self _ hδ.le, le_add_of_nonneg_right hδ.le⟩)).ne' (by rw [hc]; rfl))
    (fun x hx => hx.trans_lt (hac.trans hu)) hCovₘ
  let := Bₘ.chartedSpace
  have hBackₘ (x : {x // f x = a}) : Tendsto (fun t => H.flow ((Dₘ x).val, t)) atBot (𝓝 p') ↔
      Tendsto (fun t => A.flow (x.val, t)) atBot (𝓝 p) := by
    rw [hDₘ x]
    exact hBack p hpB x
  have hForwardₘ (x : {x // f x = a}) : Tendsto (fun t => H.flow ((Dₘ x).val, t)) atTop (𝓝 q') ↔
      D x ∈ range attach := by
    rw [hDₘ x, hFw x, hStable]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, E₀.injective hz⟩, fun ⟨z, hz⟩ => ⟨z, congrArg E₀ hz⟩⟩
  let := L₁'.chartedSpace
  obtain ⟨B₀, D₀, _⟩ := exists_regularLevelDiffeomorph_from_open_piece hDim hf hF A₀ U₀ _
    hLocal₀ (fun x y he => Subtype.ext (P₀.injOn (hU₀P x.property) (hU₀P y.property) he))
    (fun y => hPf y.val (hU₀P y.property)) hR₀
    (fun y hy => hy.trans_lt (hp.1.trans (hp.2.trans (hac.trans hu)))) hCov₀
  obtain ⟨B₁, D₁, _⟩ := exists_regularLevelDiffeomorph_from_open_piece hDim hg' hF L₁' U _
    hLocal (fun x y he => Subtype.ext (Q.injOn (hUQ x.property) (hUQ y.property) he))
    (fun y => hQg y.val (hUQ y.property)) (fun y hy => by
      rw [hDer]
      exact hReg₁ y (add_left_cancel hy))
    (fun y hy => (hl.trans (hba.trans (hac.trans (hu.trans hTopU)))).trans_eq hy.symm) hCov₁
  let := B₀.chartedSpace
  let := B₁.chartedSpace
  exact ⟨W, tW, cW, mW, hHaus, hSigma, F, P₀, q', H, hF, hpS, hp'F, hq'F, hP, hPi, hBound, hPf, hCritF, hComp,
    hChartQ, ⟨K', hKp, hK₀', hKs', hKi', hKQ'⟩, hConn, hLeftModel,
    ⟨Q.symm.trans Dq, hQModel, hQModelInv, hQModel₀, hQModelHeight, Q '' Vq, hQU, hQq, hQUS, hQUModel⟩,
    hWide, hSlopeBand,
    ⟨Bₘ, Dₘ, hDₘ, hBackₘ, hForwardₘ⟩, B₀, B₁, ⟨D₀⟩, ⟨(E₁.trans J₁).trans D₁⟩⟩

end

end Uniruledness.AbelianCover
