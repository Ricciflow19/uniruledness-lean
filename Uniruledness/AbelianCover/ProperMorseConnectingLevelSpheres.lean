import Uniruledness.AbelianCover.SmoothMorseNormalForm
import Uniruledness.AbelianCover.FiniteMorseBandGradientFlow
import Uniruledness.AbelianCover.SmoothMorseSphereTransport

/-! Apply the connecting-sphere construction directly to a
proper Morse height with finitely many critical points. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type}
  [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev Model (I : Type) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 7500000 in
/-- For a proper Morse height with a finite critical set, one
smooth gradient-like flow works simultaneously for all adjacent
critical levels. On an intermediate level, its connecting
trajectories are parametrized by the intersection of two
smoothly immersed closed embeddings of the indicated spheres
in an adapted regular-level atlas. -/
theorem exists_properMorse_smooth_connecting_level_spheres
    (f : M → ℝ) (hf : ContMDiff (Model I) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (Model I) R f p = 0}.Finite)
    (hNondegenerate : ∀ p, mfderiv (Model I) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0).det) :
    let Crit := {p : M // mfderiv (Model I) R f p = 0}
    let H (p : Crit) := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p.val) 0
    ∃ hH : ∀ p : Crit, (H p).IsSymm,
      let E (p : Crit) := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H p) (hH p) i}
      let V (p : Crit) := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H p) (hH p) i}
      ∃ (c : ∀ p : Crit, OpenPartialHomeomorph M (E p × V p)) (U : Crit → Set M)
        (W : ∀ x : M, TangentSpace (Model I) x) (Φ : M × ℝ → M) (K : Set M),
      IsCompact K ∧ (∀ x ∉ K, W x = 0) ∧
      (∀ p : Crit, IsOpen (U p) ∧ p.val ∈ U p ∧ U p ⊆ (c p).source ∧ c p p.val = 0 ∧
        ContMDiffOn (Model I) 𝓘(ℝ, E p × V p) ∞ (c p) (c p).source ∧
        ContMDiffOn 𝓘(ℝ, E p × V p) (Model I) ∞ (c p).symm (c p).target ∧
        (∀ x ∈ (c p).source, f x = f p.val + quadraticMorseFunction (c p x)) ∧
        ∀ x ∈ U p, W x = morseChartGradientField (c p) x) ∧
      ContMDiff (Model I) ((Model I).prod (Model I)) ∞ (fun x => TotalSpace.mk' (I → ℝ) x (W x)) ∧
      ContMDiff ((Model I).prod R) (Model I) ∞ Φ ∧
      (∀ x, Φ (x, 0) = x) ∧
      (∀ x, IsMIntegralCurve (I := Model I) (fun t => Φ (x, t)) W) ∧
      (∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t)) ∧
      (∀ x, (0 : ℝ) ≤ mfderiv (Model I) R f x (W x)) ∧
      (∀ p q : Crit, ∃ ε > 0, ∀ x, f x ∈ Icc (f p.val - ε) (f q.val + ε) →
        mfderiv (Model I) R f x ≠ 0 → (0 : ℝ) < mfderiv (Model I) R f x (W x)) ∧
      ∀ (p q : Crit) (b : ℝ), f p.val < b → b < f q.val →
        (∀ a : Crit, f a.val ∉ Ioo (f p.val) (f q.val)) →
        let E := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H q) (hH q) i}
        let V := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H p) (hH p) i}
        ∀ (m n d : ℕ) (hm : finrank ℝ V = m + 1) (hn : finrank ℝ E = n + 1),
        Fintype.card I = d + 1 →
        letI : Fact (finrank ℝ V = m + 1) := ⟨hm⟩
        letI : Fact (finrank ℝ E = n + 1) := ⟨hn⟩
        ∃ B : RegularLevelAtlas (I := I) f b d,
          letI := B.chartedSpace
          ∃ e : C(sphere (0 : V) 1, {y : M // f y = b}),
          ∃ j : C(sphere (0 : E) 1, {y : M // f y = b}),
            IsClosedEmbedding e ∧ IsClosedEmbedding j ∧
            ContMDiff (𝓡 m) (Model (Fin d)) ∞ e ∧ ContMDiff (𝓡 n) (Model (Fin d)) ∞ j ∧
            (∀ x, Injective (mfderiv (𝓡 m) (Model (Fin d)) e x)) ∧
            (∀ y, Injective (mfderiv (𝓡 n) (Model (Fin d)) j y)) ∧
            range e = {z : {y : M // f y = b} | Tendsto (fun t => Φ (z.val, t)) atBot (𝓝 p.val)} ∧
            range j = {z : {y : M // f y = b} | Tendsto (fun t => Φ (z.val, t)) atTop (𝓝 q.val)} := by
  classical
  dsimp only
  let Crit := {p : M // mfderiv (Model I) R f p = 0}
  let H (p : Crit) := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p.val) 0
  letI : Finite Crit := hFinite.to_subtype
  have hCharts (p : Crit) :
      ∃ hH : (H p).IsSymm,
        ∃ c : OpenPartialHomeomorph M
            (EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H p) hH i} ×
              EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H p) hH i}),
          p.val ∈ c.source ∧ c p.val = 0 ∧
          ContMDiffOn (Model I) 𝓘(ℝ, _) ∞ c c.source ∧
          ContMDiffOn 𝓘(ℝ, _) (Model I) ∞ c.symm c.target ∧
          ∀ y ∈ c.source, f y = f p.val + quadraticMorseFunction (c y) :=
    exists_manifoldSmoothMorseNormalForm_with_signature f p.val hf p.property
      (hNondegenerate p.val p.property)
  choose hH c hpC h₀ hc hci hQ using hCharts
  let E (p : Crit) := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H p) (hH p) i}
  let V (p : Crit) := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H p) (hH p) i}
  let k (p : Crit) : OpenPartialHomeomorph M (E p × V p) := c p
  let heights := f '' {x : M | mfderiv (Model I) R f x = 0}
  have hHeights : heights.Finite := hFinite.image f
  obtain ⟨l, hl⟩ := hHeights.bddBelow
  obtain ⟨u, hu⟩ := hHeights.bddAbove
  let l' := l - 1
  let u' := u + 1
  have hBand (p : Crit) : f p.val ∈ Ioo l' u' := by
    have hpH : f p.val ∈ heights := ⟨p.val, p.property, rfl⟩
    exact ⟨(sub_lt_self _ zero_lt_one).trans_le (hl hpH), (hu hpH).trans_lt (lt_add_of_pos_right _ zero_lt_one)⟩
  have hCrit (x : M) (_ : f x ∈ Icc (l' - 1) (u' + 1))
      (hx : mfderiv (Model I) R f x = 0) : x ∈ range (Subtype.val : Crit → M) :=
    ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨U, W, Φ, hU, hW, hΦ, hZero, hFlow, hAdd, hNonneg, hPos, _, hOff, hMatches, hModel⟩ :=
    exists_finiteMorseBand_gradientLikeFlow f hf (Subtype.val : Crit → M)
      Subtype.val_injective k hc hci hpC h₀ hQ (sub_lt_self _ zero_lt_one)
      (lt_add_of_pos_right _ zero_lt_one) hBand (hCompact (l' - 1) (u' + 1)) hCrit
  refine ⟨hH, k, U, W, Φ, f ⁻¹' Icc (l' - 1) (u' + 1), hCompact (l' - 1) (u' + 1),
    hOff, ?_, hW, hΦ, hZero, hFlow, hAdd, hNonneg, ?_, ?_⟩
  · intro p
    obtain ⟨hOpen, hCenter, hChart⟩ := hU p
    exact ⟨hOpen, hCenter, hChart, h₀ p, hc p, hci p, hQ p, hMatches p⟩
  · intro p q
    let ε := min (f p.val - l') (u' - f q.val)
    have hε : 0 < ε := lt_min (sub_pos.mpr (hBand p).1) (sub_pos.mpr (hBand q).2)
    have hεL : ε ≤ f p.val - l' := min_le_left _ _
    have hεU : ε ≤ u' - f q.val := min_le_right _ _
    refine ⟨ε, hε, fun x hx hReg => ?_⟩
    have hX : f x ∈ Icc l' u' :=
      ⟨(by linarith : l' ≤ f p.val - ε).trans hx.1,
        hx.2.trans (by linarith : f q.val + ε ≤ u')⟩
    apply hPos x hX
    rintro ⟨r, hr⟩
    exact hReg (hr ▸ r.property)
  · intro p q b hpb hbq hAdjacent m n d hm hn hd
    letI : Fact (finrank ℝ (V p) = m + 1) := ⟨hm⟩
    letI : Fact (finrank ℝ (E q) = n + 1) := ⟨hn⟩
    have hBetween (x : M) (hx : f x ∈ Ioo (f p.val) (f q.val)) :
        (0 : ℝ) < mfderiv (Model I) R f x (W x) := by
      have hX : f x ∈ Icc l' u' :=
        ⟨((hBand p).1.trans hx.1).le, (hx.2.trans (hBand q).2).le⟩
      exact hPos x hX (fun ⟨a, ha⟩ => hAdjacent a (ha.symm ▸ hx))
    obtain ⟨r, s, hr, hs, e, j, hE, hJ, _, _, hELimit, hJLimit, S, T, hS, hSi, hT, hTi, hES, hJT⟩ :=
      exists_morse_connecting_level_spheres f hf W hW Φ hΦ hZero hFlow hAdd hNonneg hCompact
        hpb hbq hBetween (k p) (k q) (hc p) (hc q) (hci p) (hci q) (hpC p) (hpC q) (h₀ p) (h₀ q) (hQ p) (hQ q)
        (hU p).1 (hU p).2.1 (hU p).2.2 (hU q).1 (hU q).2.1 (hU q).2.2 (hModel p) (hModel q)
    have hReg (x : M) (hx : f x = b) : mfderiv (Model I) R f x ≠ 0 := by
      have h := hBetween x (hx.symm ▸ ⟨hpb, hbq⟩)
      intro hz
      rw [hz, ContinuousLinearMap.zero_apply] at h
      exact (lt_irrefl (0 : ℝ)) h
    obtain ⟨B⟩ := exists_regularLevelAtlas f b d hd hf hReg
    let L : V p →L[ℝ] (E p × V p) := ContinuousLinearMap.inr ℝ (E p) (V p)
    let K : E q →L[ℝ] (E q × V q) := ContinuousLinearMap.inl ℝ (E q) (V q)
    have hL : Injective L := fun x y he => congrArg (Prod.snd : E p × V p → V p) he
    have hK : Injective K := fun x y he => congrArg (Prod.fst : E q × V q → E q) he
    obtain ⟨e', hE', hERange, hESm, hEImm⟩ :=
      exists_smooth_unitSphere_parametrization_of_transport (n := m) hr e hE L hL S hS hSi hES
    obtain ⟨j', hJ', hJRange, hJSm, hJImm⟩ :=
      exists_smooth_unitSphere_parametrization_of_transport (n := n) hs j hJ K hK T hT hTi hJT
    obtain ⟨hSmoothE, hImmE⟩ := B.sphere_immersion_of_ambient (n := m) e' hESm hEImm
    obtain ⟨hSmoothJ, hImmJ⟩ := B.sphere_immersion_of_ambient (n := n) j' hJSm hJImm
    refine ⟨B, e', j', hE', hJ', hSmoothE, hSmoothJ, hImmE, hImmJ, ?_, ?_⟩
    · rw [hERange]
      ext z
      exact hELimit z
    · rw [hJRange]
      ext z
      exact hJLimit z

end

end Uniruledness.AbelianCover
