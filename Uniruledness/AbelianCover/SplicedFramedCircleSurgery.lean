import Uniruledness.AbelianCover.FramedCircleSurgeryMarkedMorseTrace
import Uniruledness.AbelianCover.SplicedSingleMorseTrace
import Uniruledness.AbelianCover.FramedCircleTraceAttachingFlow

/-! A prescribed framed circle surgery can be appended to a
retained Morse band at a marked regular level. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology TopologicalSpace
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
    ∀ (_he : ContMDiffOn (E n) (E n) ∞ e e.source)
      (_hei : ContMDiffOn (E n) (E n) ∞ e.symm e.target),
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
                  (let Y' := circleSurgeryTraceHandle n (max (-(τ + r ^ 2)) (-τ - ε)) (τ + r ^ 2) (τ + 2 * s ^ 2)
                   ∃ j : Y' → W,
                     IsLocalDiffeomorph (J (ℂ × Euc (n + 1))) (S n) ∞ j ∧ Injective j ∧
                     (∀ y, F (j y) = c + quadraticMorseFunction y.val) ∧
                     (∃ y : Y', y.val = 0 ∧ j y = p) ∧
                     (∀ z : circleSurgeryTraceLowerDisk n s,
                       ∃ (x : U) (y : Y'), x.val = (D.symm (T.tube z.val)).val ∧
                         y.val = (negativeQuadraticMorseLevel τ hτ z.val).val ∧ i x = j y) ∧
                     ∃ A : CompactGradientLikeFlow (D := Fin (n + 3) → ℝ) F,
                       (∀ z : W, F z = a →
                         (Tendsto (fun t => A.flow (z, t)) atTop (𝓝 p) ↔
                           ∃ w : Circle, ∃ x : U, x.val = (D.symm (T.tube (w, 0))).val ∧ i x = z)) ∧
                       ∀ z : Circle, ∃ x : U, x.val = (D.symm (T.tube (z, 0))).val ∧
                         (∀ t ≥ 0, ∃ y : Y', y.val = (Real.exp (-t) • (Real.sqrt τ • z.val), 0) ∧
                           A.flow (i x, t) = j y) ∧ Tendsto (fun t => A.flow (i x, t)) atTop (𝓝 p)) ∧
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
  obtain ⟨G, hG, hGi, hHaus, y₀, g, hy₀, _, _, hTraceY, _, hCompact, ht₀, ht₁, H₀, _, _, hDisk, _, _,
    hSigma, hg, hCenter, hCrit, hQuadratic, hPSC, C₀, C₁, E₀, E₁, hE₀, _⟩ :=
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
  obtain ⟨ε, hε, hεδ, hεP, G', hG', hGi', hHaus', hSigma', hSource, _, hMarked, F, hF, hLeft, hRight, hBand, hCritF,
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
  let U := heightBandLowerOpen f hf.continuous (a + ε)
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
  have hCritAll : {z | mfderiv (S n) R F z = 0} =
      openOverlapGlueInl G' '' {x | mfderiv (S n) R f x.val = 0} ∪ {p} :=
    hCritF.trans (by rw [hCritOne])
  obtain ⟨Q, hpQ, hQ₀, hQ, hQi, hQEq⟩ := hQuadratic
  obtain ⟨Q', hpQ', hQ₀', hQ', hQi', hQEq'⟩ :=
    exists_quadraticMorseChart_of_openPiece V p₁ (openOverlapGlueInr G') hj hRight Q hpQ hQ₀ hQ hQi hQEq
  refine ⟨ε, hε, hεδ, hεP.trans_eq (by rw [hCenter, add_zero]), W, wT, wC, wM, hHaus', hSigma',
    F, openOverlapGlueInl G', p, hF, hi, (openOverlapGlueInl_isOpenEmbedding G').injective, hLeft,
    hBand, hHeight, hCritAll, hDist, hMorse, ⟨Q', hpQ', hQ₀', hQ', hQi', ?_⟩, ?_,
    B₀, B₁, D₀, E₁.trans D₁, hD₀⟩
  · intro z hz
    rw [← hHeight]
    exact hQEq' z hz
  · let Y' := circleSurgeryTraceHandle n (max (-(τ + r ^ 2)) (-τ - ε)) (τ + r ^ 2) (τ + 2 * s ^ 2)
    have hSub : (Y' : Set (ℂ × Euc (n + 1))) ⊆ Y := by
      intro y hy
      exact ⟨⟨(le_max_left _ _).trans_lt hy.1.1, hy.1.2⟩, hy.2⟩
    let jY (y : Y') : Y := ⟨y.val, hSub y.property⟩
    have hjY : IsLocalDiffeomorph (J (ℂ × Euc (n + 1))) (J (ℂ × Euc (n + 1))) ∞ jY :=
      isLocalDiffeomorph_to_opens (isLocalDiffeomorph_opensInclusion Y') Y (fun y => hSub y.property)
    let D_Y := diffeomorphToRealLinearChartedSpace (M := Y) (n := ∞) (circleSurgeryTraceHandleCoordinates n)
    let D_N := diffeomorphToRealLinearChartedSpace (M := N) (n := ∞) (circleSurgeryTraceRealCoordinates n)
    obtain ⟨_, hN⟩ := openOverlapGlue_isLocalDiffeomorph_inclusions G hG hGi
    let jN (y : Y') : N := openOverlapGlueInr G (jY y)
    have hjN : IsLocalDiffeomorph (J (ℂ × Euc (n + 1))) (S n) ∞ jN := fun y =>
      (((hjY y).comp _ _ (D_Y.isLocalDiffeomorph (jY y))).comp _ _ (hN (jY y))).comp _ _
        (D_N.isLocalDiffeomorph (jN y))
    have hValue (y : Y') : g (jN y) = quadraticMorseFunction y.val := hTraceY (jY y)
    have hV (y : Y') : jN y ∈ V := by
      change a - ε < c + g (jN y)
      rw [hValue]
      have h := (le_max_right (-(τ + r ^ 2)) (-τ - ε)).trans_lt y.property.1.1
      dsimp [c]
      linarith
    let jV (y : Y') : V := ⟨jN y, hV y⟩
    let jW (y : Y') : W := openOverlapGlueInr G' (jV y)
    have hjW : IsLocalDiffeomorph (J (ℂ × Euc (n + 1))) (S n) ∞ jW := fun y =>
      ((isLocalDiffeomorph_to_opens hjN V hV) y).comp _ _ (hj (jV y))
    have hInj : Injective jW := by
      intro x y hxy
      have h₁ := (openOverlapGlueInr_isOpenEmbedding G').injective hxy
      have h₂ := (openOverlapGlueInr_isOpenEmbedding G).injective (congrArg (fun v : V => v.val) h₁)
      exact Subtype.ext (congrArg (fun z : Y => z.val) h₂)
    have hValW (y : Y') : F (jW y) = c + quadraticMorseFunction y.val :=
      (hRight (jV y)).trans (congrArg (c + ·) (hValue y))
    have hJCenter : ∃ y : Y', y.val = 0 ∧ jW y = p := by
      have h₀ : y₀.val ∈ Y' := by
        have hBase := y₀.property
        have hQ₀ : quadraticMorseFunction y₀.val = 0 := (hTraceY y₀).symm.trans hCenter
        exact ⟨⟨max_lt hBase.1.1 (hQ₀.symm ▸ (by linarith : -τ - ε < 0)), hBase.1.2⟩, hBase.2⟩
      exact ⟨⟨y₀.val, h₀⟩, hy₀, rfl⟩
    have hPatchMark (z : circleSurgeryTraceLowerDisk n s) :
        ∃ (x : U) (y : Y'), x.val = (D.symm (T.tube z.val)).val ∧
          y.val = (negativeQuadraticMorseLevel τ hτ z.val).val ∧ openOverlapGlueInl G' x = jW y := by
      let xₐ := D.symm (T.tube z.val)
      let x : U := ⟨xₐ.val, xₐ.property.trans_lt (lt_add_of_pos_right a hε)⟩
      let y₀' := (circleSurgeryTraceLowerHandleLevel hτ (hr.trans hrs) ht₀ z).val
      have h₀' : y₀'.val ∈ Y' := by
        have hBase := y₀'.property
        have hQ₀' : quadraticMorseFunction y₀'.val = -τ :=
          (circleSurgeryTraceLowerHandleLevel hτ (hr.trans hrs) ht₀ z).property
        exact ⟨⟨max_lt hBase.1.1 (hQ₀'.symm ▸ (by linarith : -τ - ε < -τ)), hBase.1.2⟩, hBase.2⟩
      let y : Y' := ⟨y₀'.val, h₀'⟩
      refine ⟨x, y, rfl, rfl, (openOverlapGlueInl_eq_inr_iff G' x (jV y)).mpr ⟨?_, ?_⟩⟩
      · rw [hSource]
        change a - ε < f xₐ.val
        rw [xₐ.property]
        linarith
      · apply Subtype.ext
        change (G' x).val = jN y
        calc
          _ = (E₀ (D xₐ)).val := hMarked x xₐ.property
          _ = (H₀ (T.tube z.val)).val := by rw [D.apply_symm_apply, hE₀]
          _ = jN y := hDisk z
    refine ⟨jW, hjW, hInj, hValW, hJCenter, hPatchMark, ?_⟩
    obtain ⟨yC, hYC, hjC⟩ := hJCenter
    have hCritP : mfderiv (S n) R F p = 0 := by
      change p ∈ {z | mfderiv (S n) R F z = 0}
      rw [hCritAll]
      exact Or.inr (mem_singleton _)
    have hLowCrit (x : U) (hx : mfderiv (S n) R f x.val = 0) : f x.val < a - δ := by
      by_contra! h
      have hu : f x.val < a + ε := x.property
      exact hRf x.val ⟨h, hu.le.trans (add_le_add_right hεδ a)⟩ hx
    have hSplitCrit (z : W) (hz : mfderiv (S n) R F z = 0) :
        (∃ x : U, mfderiv (S n) R f x.val = 0 ∧ z = openOverlapGlueInl G' x) ∨ z = p := by
      have hz' : z ∈ {z | mfderiv (S n) R F z = 0} := hz
      rw [hCritAll] at hz'
      exact hz'.imp (fun ⟨x, hx, he⟩ => ⟨x, hx, he.symm⟩) mem_singleton_iff.mp
    have hcLabel : c - τ = a := by dsimp [c]; ring
    have hLo : t₀ < c - τ := by rw [hcLabel]; linarith
    have hRl (z : W) (hz : F z = t₀) : mfderiv (S n) R F z ≠ 0 := by
      intro hDz
      rcases hSplitCrit z hDz with ⟨x, hx, rfl⟩ | rfl
      · exact hR₀ x.val ((hLeft x).symm.trans hz) hx
      · rw [hHeight] at hz
        linarith
    have hRu (z : W) (hz : F z = c + τ) : mfderiv (S n) R F z ≠ 0 := by
      intro hDz
      rcases hSplitCrit z hDz with ⟨x, hx, rfl⟩ | rfl
      · rw [hLeft] at hz
        linarith [hLowCrit x hx]
      · rw [hHeight] at hz
        linarith
    have hSep (z : W) (_ : F z ∈ Icc t₀ (c + τ)) (hz : mfderiv (S n) R F z = 0)
        (hne : z ≠ jW yC) : F z ∉ Icc (c - τ) c := by
      rcases hSplitCrit z hz with ⟨x, hx, rfl⟩ | rfl
      · rw [hLeft, hcLabel]
        exact fun h => (hLowCrit x hx).not_ge ((sub_le_self _ hδ.le).trans h.1)
      · exact (hne hjC.symm).elim
    let xMark (z : Circle) : U :=
      ⟨(D.symm (T.tube (z, 0))).val, (D.symm (T.tube (z, 0))).property.trans_lt (lt_add_of_pos_right a hε)⟩
    let m (z : Circle) := openOverlapGlueInl G' (xMark z)
    have hMarkFlow (z : Circle) :
        ∃ y : Y', y.val = (negativeQuadraticMorseLevel τ hτ (z, (0 : Euc (n + 1)))).val ∧
          jW y = m z := by
      let z' : circleSurgeryTraceLowerDisk n s := ⟨(z, 0), mem_univ _, mem_ball_self (hr.trans hrs)⟩
      obtain ⟨x, y, hx, hy, hEq⟩ := hPatchMark z'
      have hx' : x = xMark z := Subtype.ext hx
      exact ⟨y, hy, hEq.symm.trans (congrArg (openOverlapGlueInl G') hx')⟩
    let : T2Space W := hHaus'
    let : SigmaCompactSpace W := hSigma'
    obtain ⟨_, _, A, _, _, _, _, hStable, hA⟩ := exists_framedCircleTrace_attachingCircle_flow F hF hBand hRl hRu
      (by simp : Fintype.card (Fin (n + 3)) = (n + 2) + 1) hMorse hτ hr (hr.trans hrs) hε hLo
      (lt_add_of_pos_right c hτ) yC hYC jW hjW hInj hValW (hjC.symm ▸ hCritP) hSep m hMarkFlow
    refine ⟨A, ?_, fun z => ⟨xMark z, rfl, (hA z).1, ?_⟩⟩
    · intro z hz
      have h := hStable z (hz.trans hcLabel.symm)
      rw [hjC] at h
      constructor
      · intro hLim
        obtain ⟨w, hw⟩ := h.mp hLim
        exact ⟨w, xMark w, rfl, hw⟩
      · rintro ⟨w, x, hx, hX⟩
        exact h.mpr ⟨w, (congrArg (openOverlapGlueInl G') (Subtype.ext hx)).symm.trans hX⟩
    · simpa only [hjC] using (hA z).2

end

end Uniruledness.AbelianCover
