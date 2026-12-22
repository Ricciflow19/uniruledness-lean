import Uniruledness.AbelianCover.ProperMorseConnectingLevelSpheres
import Uniruledness.AbelianCover.TransverseMorseConnectingOrbits

/-! A proper Morse height with finite critical set admits a
gradient-like flow with transverse connecting trajectories
for a chosen adjacent pair of complementary Morse spheres. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

private abbrev Model (I : Type) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 6500000 in
/-- For adjacent critical values with complementary connecting
spheres, a smooth gradient-like flow for the actual proper
Morse height realizes transverse connecting trajectories.
The connecting points at an intermediate level form a finite
intersection of smooth level-sphere parametrizations. -/
theorem exists_properMorse_transverse_connecting_orbits_of_finrank_le
    (f : M → ℝ) (hf : ContMDiff (Model I) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (Model I) R f p = 0}.Finite)
    (hNondegenerate : ∀ p, mfderiv (Model I) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0).det) :
    let Crit := {p : M // mfderiv (Model I) R f p = 0}
    let H (p : Crit) := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p.val) 0
    ∃ hH : ∀ p : Crit, (H p).IsSymm,
      let E₀ (p : Crit) := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H p) (hH p) i}
      let V₀ (p : Crit) := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H p) (hH p) i}
      ∃ c : ∀ p : Crit, OpenPartialHomeomorph M (E₀ p × V₀ p),
      ∀ (p q : Crit) (b : ℝ), f p.val < b → b < f q.val →
        (∀ a : Crit, f a.val ∉ Ioo (f p.val) (f q.val)) →
        let E := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H q) (hH q) i}
        let V := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H p) (hH p) i}
        ∀ (m n d : ℕ) (hm : finrank ℝ V = m + 1) (hn : finrank ℝ E = n + 1),
          Fintype.card I = d + 1 → m + n ≤ d →
          letI : Fact (finrank ℝ V = m + 1) := ⟨hm⟩
          letI : Fact (finrank ℝ E = n + 1) := ⟨hn⟩
          ∃ (B : RegularLevelAtlas (I := I) f b d)
            (W : ∀ x : M, TangentSpace (Model I) x) (Φ : M × ℝ → M),
            letI := B.chartedSpace
            ∃ (e : sphere (0 : V) 1 → {y : M // f y = b})
              (j : sphere (0 : E) 1 → {y : M // f y = b}),
                ContMDiff (Model I) ((Model I).prod (Model I)) ∞
                  (fun x => TotalSpace.mk' (I → ℝ) x (W x)) ∧
                ContMDiff ((Model I).prod R) (Model I) ∞ Φ ∧
                (∀ x, Φ (x, 0) = x) ∧
                (∀ x, IsMIntegralCurve (I := Model I) (fun t => Φ (x, t)) W) ∧
                (∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t)) ∧
                (∀ x, (0 : ℝ) ≤ mfderiv (Model I) R f x (W x)) ∧
                (∀ x, f x ∈ Ioo (f p.val) (f q.val) → (0 : ℝ) < mfderiv (Model I) R f x (W x)) ∧
                (∃ ε > 0, ∀ x, f x ∈ Icc (f p.val - ε) (f q.val + ε) →
                  mfderiv (Model I) R f x ≠ 0 → (0 : ℝ) < mfderiv (Model I) R f x (W x)) ∧
                (∀ x y, e x = j y → IsTransverseIntersectionAt
                  (D := EuclideanSpace ℝ (Fin m)) (D' := EuclideanSpace ℝ (Fin n))
                  (F := Fin d → ℝ) e j x y) ∧
                (range e ∩ range j).Finite ∧
                (∀ a : Crit, ∃ U : Set M,
                  IsOpen U ∧ a.val ∈ U ∧ U ⊆ (c a).source ∧ c a a.val = 0 ∧
                  ContMDiffOn (Model I) 𝓘(ℝ, E₀ a × V₀ a) ∞ (c a) (c a).source ∧
                  ContMDiffOn 𝓘(ℝ, E₀ a × V₀ a) (Model I) ∞ (c a).symm (c a).target ∧
                  (∀ x ∈ (c a).source, f x = f a.val + quadraticMorseFunction (c a x)) ∧
                  ∀ x ∈ U, W x = morseChartGradientField (c a) x) ∧
                ContMDiff (𝓡 m) (Model (Fin d)) ∞ e ∧ IsClosedEmbedding e ∧
                ContMDiff (𝓡 n) (Model (Fin d)) ∞ j ∧ IsClosedEmbedding j ∧
                range e = {x : {y : M // f y = b} | Tendsto (fun t => Φ (x.val, t)) atBot (𝓝 p.val)} ∧
                range j = {x : {y : M // f y = b} | Tendsto (fun t => Φ (x.val, t)) atTop (𝓝 q.val)} ∧
                range e ∩ range j =
                  {x : {y : M // f y = b} | Tendsto (fun t => Φ (x.val, t)) atBot (𝓝 p.val) ∧
                    Tendsto (fun t => Φ (x.val, t)) atTop (𝓝 q.val)} := by
  dsimp only
  obtain ⟨hH, c, U, W, Φ, K₀, hK₀, hOff, hCharts, hW, hΦ, hZero, hFlow, hAdd, hNonneg, hPos₀, hSpheres⟩ :=
    exists_properMorse_smooth_connecting_level_spheres f hf hCompact hFinite hNondegenerate
  refine ⟨hH, c, ?_⟩
  intro p q b hpb hbq hAdjacent m n d hm hn hd hDim
  obtain ⟨x, _, hx⟩ := isPreconnected_univ.intermediate_value
    (mem_univ p.val) (mem_univ q.val) hf.continuous.continuousOn
    (show b ∈ Icc (f p.val) (f q.val) from ⟨hpb.le, hbq.le⟩)
  let : Nonempty {y : M // f y = b} := ⟨⟨x, hx⟩⟩
  let V := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue
    (morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p.val) 0) (hH p) i}
  let E := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue
    (morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f q.val) 0) (hH q) i}
  let : Fact (finrank ℝ V = m + 1) := ⟨hm⟩
  let : Fact (finrank ℝ E = n + 1) := ⟨hn⟩
  obtain ⟨B, e, j, heEmb, hjEmb, he, hj, _, _, hRange⟩ := hSpheres p q b hpb hbq hAdjacent m n d hm hn hd
  let := B.chartedSpace
  let := B.isManifold
  let l := (f p.val + b) / 2
  let a₀ := (l + b) / 2
  let a₁ := (a₀ + b) / 2
  let a₂ := (a₁ + b) / 2
  let u := (b + f q.val) / 2
  have hpl : f p.val < l := by dsimp [l]; linarith
  have hlu : l < b := by dsimp [l]; linarith
  have hl : l < a₀ := by dsimp [a₀]; linarith
  have ha₀b : a₀ < b := by dsimp [a₀]; linarith
  have ha₀ : a₀ < a₁ := by dsimp [a₁]; linarith
  have ha₁b : a₁ < b := by dsimp [a₁]; linarith
  have ha₁ : a₁ < a₂ := by dsimp [a₂]; linarith
  have ha₂ : a₂ < b := by dsimp [a₂]; linarith
  have hbu : b < u := by dsimp [u]; linarith
  have huq : u < f q.val := by dsimp [u]; linarith
  obtain ⟨ε, hε, hPosBand⟩ := hPos₀ p q
  have hPos (x : M) (hx : f x ∈ Ioo (f p.val) (f q.val)) :
      (0 : ℝ) < mfderiv (Model I) R f x (W x) := by
    apply hPosBand x ⟨(sub_le_self _ hε.le).trans hx.1.le, hx.2.le.trans (le_add_of_nonneg_right hε.le)⟩
    intro h
    exact hAdjacent ⟨x, h⟩ hx
  have hStrip (x : M) (hx : f x ∈ Icc l u) :
      (0 : ℝ) < mfderiv (Model I) R f x (W x) := hPos x ⟨hpl.trans_le hx.1, hx.2.trans_lt huq⟩
  let EMap (z : {y : M // f y = b}) := Tendsto (fun t => Φ (z.val, t)) atBot (𝓝 p.val)
  let JMap (z : {y : M // f y = b}) := Tendsto (fun t => Φ (z.val, t)) atTop (𝓝 q.val)
  have hSphereDims : finrank ℝ (EuclideanSpace ℝ (Fin m)) + finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ d := by
    simpa only [finrank_euclideanSpace_fin] using hDim
  have hE : ∀ z, z ∈ range e ↔ EMap z := by
    intro z
    rw [hRange.1]
    rfl
  have hJ : ∀ z, z ∈ range j ↔ JMap z := by
    intro z
    rw [hRange.2]
    rfl
  obtain ⟨W', Ψ, e₁, hW', hΨ, hZero', hFlow', hAdd', hSlope, hUnchanged, hTrans, hFin, he₁, he₁Emb, hE', hJ', hFinal⟩ :=
    exists_gradientFlow_with_transverse_connecting_orbits f hf W hW hK₀ hOff Φ hΦ
      hZero hFlow hAdd hNonneg hl ha₀ ha₁ ha₂ hbu (hCompact l u) hStrip B hSphereDims
      p.val q.val e j he hj heEmb hE hJ
  refine ⟨B, W', Ψ, e₁, j, hW', hΨ, hZero', hFlow', hAdd',
    (fun x => (hSlope x).symm ▸ hNonneg x),
    (fun x hx => (hSlope x).symm ▸ hPos x hx),
    ⟨ε, hε, fun x hx hReg => (hSlope x).symm ▸ hPosBand x hx hReg⟩,
    hTrans, hFin, ?_, he₁, he₁Emb, hj, hjEmb, hE', hJ', hFinal⟩
  intro a
  obtain ⟨hOpen, hCenter, hChart, h₀, hc, hci, hQ, hModel⟩ := hCharts a
  let V₀ := f ⁻¹' (Icc a₁ a₂)ᶜ
  have hVO : IsOpen V₀ := isClosed_Icc.isOpen_compl.preimage hf.continuous
  have haV : a.val ∈ V₀ := by
    intro ha
    exact hAdjacent a ⟨(hpl.trans (hl.trans ha₀)).trans_le ha.1,
      ha.2.trans_lt (ha₂.trans hbq)⟩
  refine ⟨U a ∩ V₀, hOpen.inter hVO, ⟨hCenter, haV⟩, inter_subset_left.trans hChart,
    h₀, hc, hci, hQ, fun x hx => (hUnchanged x hx.2).trans (hModel x hx.1)⟩

/-- For adjacent critical values with complementary connecting
spheres, a smooth gradient-like flow for the actual proper
Morse height realizes transverse connecting trajectories.
The connecting points at an intermediate level form a finite
intersection of smooth level-sphere parametrizations. -/
theorem exists_properMorse_transverse_connecting_orbits
    (f : M → ℝ) (hf : ContMDiff (Model I) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (Model I) R f p = 0}.Finite)
    (hNondegenerate : ∀ p, mfderiv (Model I) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0).det) :
    let Crit := {p : M // mfderiv (Model I) R f p = 0}
    let H (p : Crit) := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p.val) 0
    ∃ hH : ∀ p : Crit, (H p).IsSymm,
      let E₀ (p : Crit) := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H p) (hH p) i}
      let V₀ (p : Crit) := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H p) (hH p) i}
      ∃ c : ∀ p : Crit, OpenPartialHomeomorph M (E₀ p × V₀ p),
      ∀ (p q : Crit) (b : ℝ), f p.val < b → b < f q.val →
        (∀ a : Crit, f a.val ∉ Ioo (f p.val) (f q.val)) →
        let E := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H q) (hH q) i}
        let V := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H p) (hH p) i}
        ∀ (m n d : ℕ) (hm : finrank ℝ V = m + 1) (hn : finrank ℝ E = n + 1),
          Fintype.card I = d + 1 → m + n = d →
          letI : Fact (finrank ℝ V = m + 1) := ⟨hm⟩
          letI : Fact (finrank ℝ E = n + 1) := ⟨hn⟩
          ∃ (B : RegularLevelAtlas (I := I) f b d)
            (W : ∀ x : M, TangentSpace (Model I) x) (Φ : M × ℝ → M),
            letI := B.chartedSpace
            ∃ (e : sphere (0 : V) 1 → {y : M // f y = b})
              (j : sphere (0 : E) 1 → {y : M // f y = b}),
                ContMDiff (Model I) ((Model I).prod (Model I)) ∞
                  (fun x => TotalSpace.mk' (I → ℝ) x (W x)) ∧
                ContMDiff ((Model I).prod R) (Model I) ∞ Φ ∧
                (∀ x, Φ (x, 0) = x) ∧
                (∀ x, IsMIntegralCurve (I := Model I) (fun t => Φ (x, t)) W) ∧
                (∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t)) ∧
                (∀ x, (0 : ℝ) ≤ mfderiv (Model I) R f x (W x)) ∧
                (∀ x, f x ∈ Ioo (f p.val) (f q.val) → (0 : ℝ) < mfderiv (Model I) R f x (W x)) ∧
                (∃ ε > 0, ∀ x, f x ∈ Icc (f p.val - ε) (f q.val + ε) →
                  mfderiv (Model I) R f x ≠ 0 → (0 : ℝ) < mfderiv (Model I) R f x (W x)) ∧
                (∀ x y, e x = j y → IsTransverseIntersectionAt
                  (D := EuclideanSpace ℝ (Fin m)) (D' := EuclideanSpace ℝ (Fin n))
                  (F := Fin d → ℝ) e j x y) ∧
                (range e ∩ range j).Finite ∧
                (∀ a : Crit, ∃ U : Set M,
                  IsOpen U ∧ a.val ∈ U ∧ U ⊆ (c a).source ∧ c a a.val = 0 ∧
                  ContMDiffOn (Model I) 𝓘(ℝ, E₀ a × V₀ a) ∞ (c a) (c a).source ∧
                  ContMDiffOn 𝓘(ℝ, E₀ a × V₀ a) (Model I) ∞ (c a).symm (c a).target ∧
                  (∀ x ∈ (c a).source, f x = f a.val + quadraticMorseFunction (c a x)) ∧
                  ∀ x ∈ U, W x = morseChartGradientField (c a) x) ∧
                ContMDiff (𝓡 m) (Model (Fin d)) ∞ e ∧ IsClosedEmbedding e ∧
                ContMDiff (𝓡 n) (Model (Fin d)) ∞ j ∧ IsClosedEmbedding j ∧
                range e = {x : {y : M // f y = b} | Tendsto (fun t => Φ (x.val, t)) atBot (𝓝 p.val)} ∧
                range j = {x : {y : M // f y = b} | Tendsto (fun t => Φ (x.val, t)) atTop (𝓝 q.val)} ∧
                range e ∩ range j =
                  {x : {y : M // f y = b} | Tendsto (fun t => Φ (x.val, t)) atBot (𝓝 p.val) ∧
                    Tendsto (fun t => Φ (x.val, t)) atTop (𝓝 q.val)} := by
  dsimp only
  obtain ⟨hH, c, h⟩ := exists_properMorse_transverse_connecting_orbits_of_finrank_le
    f hf hCompact hFinite hNondegenerate
  exact ⟨hH, c, fun p q b hpb hbq hAdj m n d hm hn hd hDim =>
    h p q b hpb hbq hAdj m n d hm hn hd hDim.le⟩

end

end Uniruledness.AbelianCover
