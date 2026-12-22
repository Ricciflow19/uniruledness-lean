import Uniruledness.AbelianCover.FiniteMorseFlowConnectionElimination
import Uniruledness.AbelianCover.IndexOneMorseFlowIsolation
import Uniruledness.AbelianCover.RegularLevelAvoidsMorseBackwardSheets
import Uniruledness.AbelianCover.MorseBackwardSheetsInOpenManifold

/-! Simultaneously remove the connections between
finitely many index-one critical points by perturbing
the gradient in disjoint regular strips. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {I M Q : Type} [Fintype I] [DecidableEq I] [Finite Q]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 14000000 in
/-- Perturb a compactly supported gradient-like flow in
regular strips below the index-one points. The height
slope is preserved, the local Morse fields are unchanged,
and no index-one point connects to a higher one. -/
theorem exists_no_connections_between_index_one_points_by_regular_strip_perturbations
    (f : M → ℝ) (hf : ContMDiff (J I) R ∞ f) (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    (p : Q → M) (hp : Injective (f ∘ p))
    (l a₀ a₁ a₂ b u : Q → ℝ)
    (hL : ∀ q, l q < a₀ q) (hA₀ : ∀ q, a₀ q < a₁ q) (hA₁ : ∀ q, a₁ q < a₂ q)
    (hA₂ : ∀ q, a₂ q < b q) (hB : ∀ q, b q < u q) (hBQ : ∀ q, b q < f (p q))
    (hSep : ∀ s q, f (p s) < f (p q) → f (p s) < l q)
    {d : ℕ} (hDim : Fintype.card I = d + 1)
    {D E : Q → Type}
    [∀ q, NormedAddCommGroup (D q)] [∀ q, InnerProductSpace ℝ (D q)] [∀ q, FiniteDimensional ℝ (D q)]
    [∀ q, NormedAddCommGroup (E q)] [∀ q, InnerProductSpace ℝ (E q)] [∀ q, FiniteDimensional ℝ (E q)]
    (hD : ∀ q, finrank ℝ (D q) = 1) (hE : ∀ q, finrank ℝ (E q) < Fintype.card I)
    (c : ∀ q, OpenPartialHomeomorph M (D q × E q))
    (hCi : ∀ q, ContMDiffOn 𝓘(ℝ, D q × E q) (J I) ∞ (c q).symm (c q).target)
    (h₀ : ∀ q, c q (p q) = 0)
    (U : Q → Set M) (hU : ∀ q, IsOpen (U q)) (hpU : ∀ q, p q ∈ U q) (hUS : ∀ q, U q ⊆ (c q).source)
    (hNoStrip : ∀ j q x, x ∈ U j → f x ∉ Icc (a₁ q) (a₂ q))
    (r R₀ : Q → ℝ) (hr : ∀ q, 0 < r q) (hrR : ∀ q, r q < R₀ q)
    (hBall : ∀ q z, z ∈ ball (0 : D q × E q) (R₀ q) → z ∈ (c q).target ∧ (c q).symm z ∈ U q)
    (hSphere : ∀ q, Nonempty (sphere (0 : D q) (r q)))
    (hRef : ∀ q (v : sphere (0 : D q) (r q)), f ((c q).symm (v.val, 0)) = b q)
    (A : CompactGradientLikeFlow (D := I → ℝ) f)
    (hMatch : ∀ q x, x ∈ U q → A.field x = morseChartGradientField (c q) x)
    (hPos : ∀ q x, f x ∈ Icc (l q) (u q) → (0 : ℝ) < mfderiv (J I) R f x (A.field x)) :
    ∃ G : CompactGradientLikeFlow (D := I → ℝ) f,
      (∀ x, mfderiv (J I) R f x (G.field x) = mfderiv (J I) R f x (A.field x)) ∧
      (∀ x, (∀ q, f x ∉ Icc (a₁ q) (a₂ q)) → G.field x = A.field x) ∧
      ∀ s q, f (p s) < f (p q) → ¬ G.connects (p s) (p q) := by
  classical
  let adm (G : CompactGradientLikeFlow (D := I → ℝ) f) :=
    (∀ x, mfderiv (J I) R f x (G.field x) = mfderiv (J I) R f x (A.field x)) ∧
    ∀ x, (∀ q, f x ∉ Icc (a₁ q) (a₂ q)) → G.field x = A.field x
  have step (G : CompactGradientLikeFlow (D := I → ℝ) f) (hG : adm G) (q : Q) :
      ∃ H : CompactGradientLikeFlow (D := I → ℝ) f, adm H ∧
        (∀ j : Q, f (p j) < f (p q) → ¬ H.connects (p j) (p q)) ∧
        ∀ j : Q, f (p j) < f (p q) → ∀ k : Q, H.connects (p k) (p j) → G.connects (p k) (p j) := by
    have hSame (j : Q) (x : M) (hx : x ∈ U j) : G.field x = morseChartGradientField (c j) x :=
      (hG.2 x (fun k => hNoStrip j k x hx)).trans (hMatch j x hx)
    have hModel (j : Q) (z : D j × E j) {a t : ℝ} (hStart : (0 : ℝ) ∈ Ioo a t)
        (hDom : ∀ w ∈ Ioo a t, quadraticMorseGradientFlow w z ∈ (c j).target ∧
          (c j).symm (quadraticMorseGradientFlow w z) ∈ U j) :
        ∀ w ∈ Ioo a t, G.flow ((c j).symm z, w) = (c j).symm (quadraticMorseGradientFlow w z) :=
      morseGradientFlow_eq_quadratic_in_chart_interval (c j) (hCi j) G.field G.smooth_field
        G.flow G.flow_zero G.integral_curve (hSame j) z hStart hDom
    have hPos' (x : M) (hx : f x ∈ Icc (l q) (u q)) :
        (0 : ℝ) < mfderiv (J I) R f x (G.field x) := by rw [hG.1]; exact hPos q x hx
    have hlb := (hL q).trans ((hA₀ q).trans ((hA₁ q).trans (hA₂ q)))
    have hSlope' (x : M) (hx : f x = b q) : (0 : ℝ) < mfderiv (J I) R f x (G.field x) :=
      hPos' x ⟨hx.symm ▸ hlb.le, hx.symm ▸ (hB q).le⟩
    have hReg (x : M) (hx : f x ∈ Icc (l q) (u q)) : mfderiv (J I) R f x ≠ 0 := by
      intro h
      have hh := hPos' x hx
      rw [h, zero_apply] at hh
      exact (lt_irrefl 0) hh
    obtain ⟨L⟩ := exists_regularLevelAtlas f (b q) d hDim hf
      (fun x hx => hReg x ⟨hx.symm ▸ hlb.le, hx.symm ▸ (hB q).le⟩)
    let P := p '' {s | f (p s) < f (p q)}
    have hPF : P.Finite := (Set.toFinite _).image p
    let : Countable P := hPF.to_subtype.to_countable
    have hPB : P ⊆ f ⁻¹' Iio (b q) := by
      rintro _ ⟨j, hj, rfl⟩
      exact (hSep j q hj).trans hlb
    have hData (y : P) (V : Opens M) :
        ∃ n : ℕ, n < Fintype.card I ∧
          let H := EuclideanSpace ℝ (Fin n)
          ∃ (B : ℕ → Opens H) (j : ∀ k, B k → V),
            (∀ k, ContMDiff 𝓘(ℝ, H) (J I) ∞ (j k)) ∧
            {x : V | Tendsto (fun t => G.flow (x.val, t)) atBot (𝓝 y.val)} = ⋃ k, range (j k) := by
      obtain ⟨j, _, hj⟩ := y.property
      refine ⟨finrank ℝ (E j), hE j, ?_⟩
      rw [← hj]
      exact exists_euclidean_open_cover_of_morse_backward_sheet (c j) (h₀ j) (hCi j)
        G.flow G.smooth_flow G.flow_zero G.flow_add (hU j) (hpU j) (hUS j) (hModel j) V
    let δ := min (b q - l q) (u q - b q) / 2
    have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hlb) (sub_pos.mpr (hB q)))
    have hδSub : Icc (b q - δ) (b q + δ) ⊆ Icc (l q) (u q) := by
      have hmin := (half_le_self (lt_min (sub_pos.mpr hlb) (sub_pos.mpr (hB q))).le)
      have h₁ : δ ≤ b q - l q := hmin.trans (min_le_left _ _)
      have h₂ : δ ≤ u q - b q := hmin.trans (min_le_right _ _)
      exact Icc_subset_Icc (by linarith) (by linarith)
    have hDense (S : Set {z : M // f z = b q}) (hS : IsOpen S) (hSN : S.Nonempty) :
        ∃ x ∈ S, ∀ y ∈ P, ¬ Tendsto (fun t => G.flow (x.val, t)) atBot (𝓝 y) := by
      obtain ⟨x, hx, h⟩ :=
        exists_point_in_open_regular_level_avoiding_countable_backward_sheets f hf G.field G.smooth_field
          G.flow G.smooth_flow G.flow_zero G.integral_curve G.flow_add G.nonnegative_height
          hδ (hCompact _ _) (fun x hx => hReg x (hδSub hx)) hSlope' P hData hS hSN
      exact ⟨x, hx, fun y hy => h ⟨y, hy⟩⟩
    obtain ⟨W, Φ, K, hK, hZeroOff, hW, hΦ, hZero, hFlow, hAdd, hSlope, hEq, hEarlier, hAvoid⟩ :=
      exists_gradientFlow_isolating_index_one_point_from_lower_basins f hf G.field G.smooth_field
        G.compact_support G.zero_off_support G.flow G.smooth_flow G.flow_zero G.integral_curve G.flow_add
        G.nonnegative_height (hL q) (hA₀ q) (hA₁ q) (hA₂ q) (hB q) (hCompact _ _) hPos' L
        (c q) (h₀ q) (hU q) (hpU q) (hUS q) (hModel q) (hD q) (hr q) (hrR q) (hBQ q)
        (hBall q) (hRef q) (Classical.choice (hSphere q)) P hPB hDense
    let H : CompactGradientLikeFlow (D := I → ℝ) f :=
      ⟨W, Φ, K, hK, hZeroOff, hW, hΦ, hZero, hFlow, hAdd,
        fun x => (hSlope x).symm ▸ G.nonnegative_height x⟩
    refine ⟨H, ⟨fun x => (hSlope x).trans (hG.1 x), fun x hx => (hEq x (hx q)).trans (hG.2 x hx)⟩, ?_, ?_⟩
    · rintro s hs ⟨x, hsLim, hqLim⟩
      exact hAvoid x (p s) ⟨s, hs, rfl⟩ hqLim hsLim
    · rintro s hs j ⟨x, hjLim, hsLim⟩
      have he := hEarlier x (p s) ((hSep s q hs).trans ((hL q).trans (hA₀ q))) hsLim
      exact ⟨x, hjLim.congr (fun t => (he t).symm), hsLim.congr (fun t => (he t).symm)⟩

  obtain ⟨G, ⟨hSlope, hOff⟩, hNo⟩ :=
    exists_compactGradientLikeFlow_without_connections_of_local_perturbations f p hp adm A
      ⟨fun _ => rfl, fun _ _ => rfl⟩ step
  exact ⟨G, hSlope, hOff, hNo⟩

end

end Uniruledness.AbelianCover
