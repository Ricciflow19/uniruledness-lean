import Uniruledness.AbelianCover.ProperMorseTransverseConnectingOrbits
import Uniruledness.AbelianCover.SeparableTubeOfConnectingGradientOrbit
import Uniruledness.AbelianCover.ConnectingMorseTubeCriticalPoints

/-! For an adjacent-index pair in a proper Morse height,
the finite transverse connections have separable
neighborhoods that include both critical endpoints. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

private abbrev Model (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev J (I : Type) [Fintype I] := Model (I → ℝ)
private abbrev R := Model ℝ

private theorem finrank_morse_eigenspaces_add
    (H : Matrix I I ℝ) (hH : H.IsSymm) :
    finrank ℝ (EuclideanSpace ℝ {i : I // morseNegativeEigenvalue H hH i}) +
      finrank ℝ (EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue H hH i}) = Fintype.card I := by
  rw [finrank_euclideanSpace, finrank_euclideanSpace, Fintype.card_subtype_compl]
  exact Nat.add_sub_of_le (Fintype.card_subtype_le (morseNegativeEigenvalue H hH))

/-- A separable chart of one compact connecting orbit,
with its endpoint critical set identified. -/
def HasSeparableMorseOrbitTube
    (E V : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : M → ℝ) (Φ : M × ℝ → M) (x p q : M) : Prop :=
  ∃ (v : V) (_ : ‖v‖ = 1) (r : ℝ) (U : Set ℝ)
    (T : OpenPartialHomeomorph (ℝ × (E × OrthogonalTo v)) M),
      0 < r ∧ IsOpen U ∧ Icc 0 1 ⊆ U ∧ T.source = U ×ˢ ball 0 r ∧
      ContMDiffOn (Model (ℝ × (E × OrthogonalTo v))) (J I) ∞ T T.source ∧
      ContMDiffOn (J I) (Model (ℝ × (E × OrthogonalTo v))) ∞ T.symm T.target ∧
      T (0, 0) = p ∧ T (1, 0) = q ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∃ t, T (s, 0) = Φ (x, t)) ∧
      (∀ z ∈ T.source, f (T z) =
        connectingOrbitCompactHeight (f p) (f q) z.1 + quadraticMorseFunction z.2) ∧
      {y ∈ T.target | mfderiv (J I) R f y = 0} = {p, q}

set_option maxHeartbeats 6900000 in
set_option maxRecDepth 1300 in
/-- For a complementary pair of transported level spheres,
the modified gradient flow has finite transverse connecting
points. Each gives a separable chart of the actual compact
orbit, with precisely the two specified critical points. -/
theorem exists_properMorse_transverse_connecting_tubes
    (f : M → ℝ) (hf : ContMDiff (J I) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J I) R f p = 0}.Finite)
    (hNondegenerate : ∀ p, mfderiv (J I) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0).det) :
    let Crit := {p : M // mfderiv (J I) R f p = 0}
    let H (p : Crit) := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p.val) 0
    ∃ hH : ∀ p : Crit, (H p).IsSymm,
      let E (p : Crit) := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H p) (hH p) i}
      let V (p : Crit) := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H p) (hH p) i}
      ∀ (p q : Crit) (b : ℝ), f p.val < b → b < f q.val →
        (∀ a : Crit, f a.val ∉ Ioo (f p.val) (f q.val)) →
        ∀ (m n d : ℕ) (hm : finrank ℝ (V p) = m + 1) (hn : finrank ℝ (E q) = n + 1),
          Fintype.card I = d + 1 → m + n = d → 1 < d →
          letI : Fact (finrank ℝ (V p) = m + 1) := ⟨hm⟩
          letI : Fact (finrank ℝ (E q) = n + 1) := ⟨hn⟩
          ∃ (B : RegularLevelAtlas (I := I) f b d) (Φ : M × ℝ → M),
            letI := B.chartedSpace
            let N := {y : M // f y = b}
            ∃ (e : sphere (0 : V p) 1 → N) (j : sphere (0 : E q) 1 → N),
              (∀ x y, e x = j y → IsTransverseIntersectionAt
                (D := EuclideanSpace ℝ (Fin m)) (D' := EuclideanSpace ℝ (Fin n))
                (F := Fin d → ℝ) e j x y) ∧
              (range e ∩ range j).Finite ∧
              range e ∩ range j =
                {x : N | Tendsto (fun t => Φ (x.val, t)) atBot (𝓝 p.val) ∧
                  Tendsto (fun t => Φ (x.val, t)) atTop (𝓝 q.val)} ∧
              ∀ x ∈ range e ∩ range j,
                HasSeparableMorseOrbitTube (I := I) (E p) (V p) f Φ x.val p.val q.val := by
  dsimp only
  obtain ⟨hH, c, hConnections⟩ :=
    exists_properMorse_transverse_connecting_orbits f hf hCompact hFinite hNondegenerate
  refine ⟨hH, ?_⟩
  intro p q b hpb hbq hAdjacent m n d hm hn hd hmn hd'
  obtain ⟨B, W, Φ, e, j, hW, hΦ, hZero, hFlow, hAdd, hNonneg, hPos, _, hTrans, hFinite',
    hCharts, _, _, _, _, _, _, hIntersection⟩ :=
    hConnections p q b hpb hbq hAdjacent m n d hm hn hd hmn
  let := B.chartedSpace
  refine ⟨B, Φ, e, j, hTrans, hFinite', hIntersection, ?_⟩
  intro x hx
  have hLimit : x ∈ {z | Tendsto (fun t => Φ (z.val, t)) atBot (𝓝 p.val) ∧
      Tendsto (fun t => Φ (z.val, t)) atTop (𝓝 q.val)} := hIntersection ▸ hx
  obtain ⟨U₀, hU₀, hpU, hSub₀, hp₀, hc₀, hci₀, hHeight₀, hMatch₀⟩ := hCharts p
  obtain ⟨U₁, hU₁, hqU, hSub₁, hq₀, hc₁, hci₁, hHeight₁, hMatch₁⟩ := hCharts q
  have hDimP := finrank_morse_eigenspaces_add _ (hH p)
  have hDimQ := finrank_morse_eigenspaces_add _ (hH q)
  rw [hd] at hDimP hDimQ
  let Ep := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue _ (hH p) i}
  let Vp := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue _ (hH p) i}
  let Eq := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue _ (hH q) i}
  let Vq := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue _ (hH q) i}
  change finrank ℝ Ep + finrank ℝ Vp = d + 1 at hDimP
  change finrank ℝ Eq + finrank ℝ Vq = d + 1 at hDimQ
  change finrank ℝ Vp = m + 1 at hm
  change finrank ℝ Eq = n + 1 at hn
  have hIndex : finrank ℝ Eq = finrank ℝ Ep + 1 := by omega
  have hCoindex : finrank ℝ Vp = finrank ℝ Vq + 1 := by omega
  obtain ⟨v, hv, r, U, T, hr, hU, hKU, hTS, hT, hTi, hT₀, hT₁, hCore, hProfile⟩ :=
    exists_separable_tube_of_connecting_gradient_orbit f hf W hW Φ hΦ hZero hFlow hAdd hNonneg
      hCompact hpb hbq x hPos hLimit.1 hLimit.2 B hd' hDimP hIndex hCoindex
      (c p) (c q) hc₀ hci₀ hc₁ hci₁ hp₀ hq₀ hHeight₀ hHeight₁ hU₀ hU₁ hpU hqU hSub₀ hSub₁ hMatch₀ hMatch₁
  have hAt₀ : ((0 : ℝ), (0 : Ep × OrthogonalTo v)) ∈ T.source := by
    rw [hTS]
    exact ⟨hKU ⟨le_rfl, zero_le_one⟩, mem_ball_self hr⟩
  have hAt₁ : ((1 : ℝ), (0 : Ep × OrthogonalTo v)) ∈ T.source := by
    rw [hTS]
    exact ⟨hKU ⟨zero_le_one, le_rfl⟩, mem_ball_self hr⟩
  exact ⟨v, hv, r, U, T, hr, hU, hKU, hTS, hT, hTi, hT₀, hT₁, hCore, hProfile,
    critical_set_in_connecting_morse_tube hf (hpb.trans hbq) T hT hTi hAt₀ hAt₁ hT₀ hT₁ hProfile⟩

end

end Uniruledness.AbelianCover
