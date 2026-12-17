import Uniruledness.AbelianCover.ProperMorseTransverseConnectingOrbits
import Uniruledness.AbelianCover.ExtendedArcOfUniqueMorseConnection

/-! Apply the extended arc construction to transverse
connections of the gradient flow of a proper Morse height. -/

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

/-- An extended orbit arc through both endpoint charts and
out along the two opposite branches. -/
def HasExtendedMorseOrbitArc
    {E V E' V' : Type} [NormedAddCommGroup E] [NormedAddCommGroup V]
    [NormedAddCommGroup E'] [NormedAddCommGroup V'] [NormedSpace ℝ V] [NormedSpace ℝ E']
    (c₀ : OpenPartialHomeomorph M (E × V)) (c₁ : OpenPartialHomeomorph M (E' × V'))
    (f : M → ℝ) (W : ∀ y : M, TangentSpace (J I) y) (Φ : M × ℝ → M) (x p q : M) : Prop :=
  let H := extendedConnectingOrbitHeight (f p) (f q) 1
  ∃ (l u : ℝ) (Γ : ℝ → M) (y₀ y₁ : M) (v : V) (w : E'),
    l < 0 ∧ 1 < u ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
    InjOn Γ (Icc l u) ∧ (∀ s ∈ Icc l u, ContMDiffAt R (J I) ∞ Γ s) ∧
    Γ 0 = p ∧ Γ 1 = q ∧ (∀ s ∈ Icc l u, f (Γ s) = H s) ∧
    f q < H l ∧ H u < f p ∧ deriv H l < 0 ∧ deriv H u < 0 ∧
    (∀ s ∈ Icc l u, s ≠ 0 → s ≠ 1 → (0 : ℝ) < mfderiv (J I) R f (Γ s) (W (Γ s))) ∧
    (∀ s ∈ Ico l 0, ∃ t, Γ s = Φ (y₀, t)) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, ∃ t, Γ s = Φ (x, t)) ∧
    (∀ s ∈ Ioc 1 u, ∃ t, Γ s = Φ (y₁, t)) ∧
    (Γ =ᶠ[𝓝 0] fun s => c₀.symm (0, connectingOrbitInitialRadius (f p) (f q) s • v)) ∧
    (Γ =ᶠ[𝓝 1] fun s => c₁.symm (connectingOrbitTerminalRadius (f p) (f q) s • w, 0))

set_option maxHeartbeats 6900000 in
set_option maxRecDepth 1300 in
/-- For adjacent critical values, the unique transverse
connection, when it exists, lies in an extended orbit arc
whose endpoint heights straddle both critical values. -/
theorem exists_properMorse_extended_arcs_of_unique_connection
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
      ∃ c : ∀ p : Crit, OpenPartialHomeomorph M (E p × V p),
      ∀ (p q : Crit) (b : ℝ), f p.val < b → b < f q.val →
        (∀ a : Crit, f a.val ∉ Ioo (f p.val) (f q.val)) →
        ∀ (m n d : ℕ) (hm : finrank ℝ (V p) = m + 1) (hn : finrank ℝ (E q) = n + 1),
          Fintype.card I = d + 1 → m + n = d →
          letI : Fact (finrank ℝ (V p) = m + 1) := ⟨hm⟩
          letI : Fact (finrank ℝ (E q) = n + 1) := ⟨hn⟩
          ∃ (B : RegularLevelAtlas (I := I) f b d)
            (W : ∀ y : M, TangentSpace (J I) y) (Φ : M × ℝ → M),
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
                HasExtendedMorseOrbitArc (I := I) (c p) (c q) f W Φ x.val p.val q.val := by
  dsimp only
  obtain ⟨hH, c, hConnections⟩ :=
    exists_properMorse_transverse_connecting_orbits f hf hCompact hFinite hNondegenerate
  refine ⟨hH, c, ?_⟩
  intro p q b hpb hbq hAdjacent m n d hm hn hd hmn
  obtain ⟨B, W, Φ, e, j, hW, hΦ, hZero, hFlow, hAdd, hNonneg, _, hWide, hTrans, hFinite',
    hCharts, _, _, _, _, _, _, hIntersection⟩ :=
    hConnections p q b hpb hbq hAdjacent m n d hm hn hd hmn
  let := B.chartedSpace
  refine ⟨B, W, Φ, e, j, hTrans, hFinite', hIntersection, ?_⟩
  intro x hx hUnique
  have hLimit : x ∈ {z | Tendsto (fun t => Φ (z.val, t)) atBot (𝓝 p.val) ∧
      Tendsto (fun t => Φ (z.val, t)) atTop (𝓝 q.val)} := hIntersection ▸ hx
  have hx' : f x.val ∈ Ioo (f p.val) (f q.val) := x.property.symm ▸ ⟨hpb, hbq⟩
  have hUnique' (z : M) (hz : f z = f x.val)
      (hp : Tendsto (fun t => Φ (z, t)) atBot (𝓝 p.val))
      (hq : Tendsto (fun t => Φ (z, t)) atTop (𝓝 q.val)) : z = x.val := by
    let y : {z : M // f z = b} := ⟨z, hz.trans x.property⟩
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
  obtain ⟨U₀, hU₀, hpU, hSub₀, hp₀, _, hci₀, hHeight₀, hMatch₀⟩ := hCharts p
  obtain ⟨U₁, hU₁, hqU, hSub₁, hq₀, _, hci₁, hHeight₁, hMatch₁⟩ := hCharts q
  exact exists_extended_arc_of_unique_morse_connection f hf W hW Φ hΦ hZero hFlow hAdd hNonneg
    (hCompact (f p.val) (f q.val)) hx' hLimit.1 hLimit.2 hUnique'
    (exists_wider_band_with_positive_regular_slope f (fun z => mfderiv (J I) R f z (W z))
      hFinite (hpb.trans hbq) hOnly hWide) (c p) (c q) hci₀ hci₁ hp₀ hq₀
    hHeight₀ hHeight₁ hU₀ hU₁ hpU hqU hSub₀ hSub₁ hMatch₀ hMatch₁

end

end Uniruledness.AbelianCover
