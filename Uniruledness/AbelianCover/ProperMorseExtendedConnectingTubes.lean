import Uniruledness.AbelianCover.ProperMorseTransverseConnectingOrbits
import Uniruledness.AbelianCover.ExtendedSeparableTubeOfUniqueMorseConnection

/-! Extended separable tubes of the actual unique
transverse connection in a proper Morse height. -/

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

/-- A uniform-width separable chart covering the central
connection and both of its opposite branches past the
other endpoint's critical height. -/
def HasExtendedSeparableMorseOrbitTube
    (E V : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : M → ℝ) (Φ : M × ℝ → M) (x p q : M) : Prop :=
  let H := extendedConnectingOrbitHeight (f p) (f q) 1
  ∃ (v : V) (_ : ‖v‖ = 1) (l u r : ℝ) (U : Set ℝ)
    (T : OpenPartialHomeomorph (ℝ × (E × OrthogonalTo v)) M),
      l < 0 ∧ 1 < u ∧ 0 < r ∧ IsOpen U ∧ Icc l u ⊆ U ∧ T.source = U ×ˢ ball 0 r ∧
      ContMDiffOn (Model (ℝ × (E × OrthogonalTo v))) (J I) ∞ T T.source ∧
      ContMDiffOn (J I) (Model (ℝ × (E × OrthogonalTo v))) ∞ T.symm T.target ∧
      T (0, 0) = p ∧ T (1, 0) = q ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∃ t, T (s, 0) = Φ (x, t)) ∧
      (∀ z ∈ T.source, f (T z) = H z.1 + quadraticMorseFunction z.2) ∧
      f q < H l ∧ H u < f p ∧ deriv H l < 0 ∧ deriv H u < 0 ∧
      {y ∈ T.target | mfderiv (J I) R f y = 0} = {p, q}

set_option maxHeartbeats 8200000 in
set_option maxRecDepth 1500 in
/-- At a unique transverse intersection of adjacent Morse
spheres, the actual extended trajectory has a uniform
separable neighborhood whose ends cross the opposite
critical heights. -/
theorem exists_properMorse_extended_connecting_tubes
    (f : M → ℝ) (hf : ContMDiff (J I) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J I) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (J I) R f p = 0})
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
          ∃ (B : RegularLevelAtlas (I := I) f b d)
            (Φ : M × ℝ → M),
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
              ∀ x ∈ range e ∩ range j, (∀ z ∈ range e ∩ range j, z = x) →
                HasExtendedSeparableMorseOrbitTube (I := I) (E p) (V p) f Φ x.val p.val q.val := by
  dsimp only
  obtain ⟨hH, c, hConnections⟩ :=
    exists_properMorse_transverse_connecting_orbits f hf hCompact hFinite hNondegenerate
  refine ⟨hH, ?_⟩
  intro p q b hpb hbq hAdjacent m n d hm hn hd hmn hd'
  obtain ⟨B, W, Φ, e, j, hW, hΦ, hZero, hFlow, hAdd, hNonneg, hPos, hWide, hTrans, hFinite',
    hCharts, _, _, _, _, _, _, hIntersection⟩ :=
    hConnections p q b hpb hbq hAdjacent m n d hm hn hd hmn
  let := B.chartedSpace
  refine ⟨B, Φ, e, j, hTrans, hFinite', hIntersection, ?_⟩
  intro x hx hUnique
  have hLimit : x ∈ {z | Tendsto (fun t => Φ (z.val, t)) atBot (𝓝 p.val) ∧
      Tendsto (fun t => Φ (z.val, t)) atTop (𝓝 q.val)} := hIntersection ▸ hx
  have hUnique' (z : M) (hz : f z = b)
      (hp : Tendsto (fun t => Φ (z, t)) atBot (𝓝 p.val))
      (hq : Tendsto (fun t => Φ (z, t)) atTop (𝓝 q.val)) : z = x.val := by
    let y : {z : M // f z = b} := ⟨z, hz⟩
    have hY : y ∈ range e ∩ range j := hIntersection.symm ▸ (show
      y ∈ {z | Tendsto (fun t => Φ (z.val, t)) atBot (𝓝 p.val) ∧
        Tendsto (fun t => Φ (z.val, t)) atTop (𝓝 q.val)} from ⟨hp, hq⟩)
    exact congrArg Subtype.val (hUnique y hY)
  have hOnly (z : M) (hz : mfderiv (J I) R f z = 0)
      (hZ : f z ∈ Icc (f p.val) (f q.val)) : z = p.val ∨ z = q.val := by
    rcases hZ.1.eq_or_lt with hP | hP
    · exact Or.inl (hDistinct hz p.property hP.symm)
    rcases hZ.2.eq_or_lt with hQ | hQ
    · exact Or.inr (hDistinct hz q.property hQ)
    exact (hAdjacent ⟨z, hz⟩ ⟨hP, hQ⟩).elim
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
  obtain ⟨v, hv, l, u, r, U, _, T, hl, hu, hr, hU, hKU, hTS, hT, hTi, hpT, hqT,
    _, hOrbit, hProfile, hOutL, hOutR, hDerL, hDerR, hCrit, _, _⟩ :=
    exists_extended_separable_tube_of_unique_morse_connection f hf W hW Φ hΦ hZero hFlow hAdd hNonneg
      (hCompact (f p.val) (f q.val)) hpb hbq x hPos hLimit.1 hLimit.2 hUnique'
      (exists_wider_band_with_positive_regular_slope f (fun z => mfderiv (J I) R f z (W z))
        hFinite (hpb.trans hbq) hOnly hWide) B hd'  hDimP hIndex hCoindex
      (c p) (c q) hc₀ hci₀ hc₁ hci₁ hp₀ hq₀ hHeight₀ hHeight₁ hU₀ hU₁ hpU hqU hSub₀ hSub₁ hMatch₀ hMatch₁
  exact ⟨v, hv, l, u, r, U, T, hl, hu, hr, hU, hKU, hTS, hT, hTi, hpT, hqT, hOrbit,
    hProfile, hOutL, hOutR, hDerL, hDerR, hCrit⟩

end

end Uniruledness.AbelianCover
