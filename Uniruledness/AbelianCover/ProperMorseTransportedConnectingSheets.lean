import Uniruledness.AbelianCover.ProperMorseTransverseConnectingOrbits
import Uniruledness.AbelianCover.TransverseHitsBeyondUniqueMorseConnection

/-! Compact pieces of the actual two connecting spheres,
away from their unique intersection, can be transported
across the critical heights. -/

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

set_option maxHeartbeats 7300000 in
set_option maxRecDepth 1300 in
/-- When the transverse connecting spheres have one
intersection, their compact pieces away from that point
embed smoothly along the flow beyond the opposite critical
heights. -/
theorem exists_properMorse_transported_compact_connecting_sheets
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
          Fintype.card I = d + 1 → m + n = d →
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
                ∀ K₀ K₁ : Set M, IsCompact K₀ → IsCompact K₁ →
                K₀ ⊆ Subtype.val '' (range e \ {x}) → K₁ ⊆ Subtype.val '' (range j \ {x}) →
                ∃ a < f p.val, ∃ b' > f q.val,
                  ∃ j₀ : C(K₀, {z : M // f z = b'}), ∃ j₁ : C(K₁, {z : M // f z = a}),
                  IsClosedEmbedding j₀ ∧ IsClosedEmbedding j₁ ∧
                  (∀ z : K₀, ∃ t, (j₀ z).val = Φ (z.val, t)) ∧
                  (∀ z : K₁, ∃ t, (j₁ z).val = Φ (z.val, t)) ∧
                  ∃ (S₀ S₁ : M → M) (U₀ U₁ : Set M),
                    IsOpen U₀ ∧ IsOpen U₁ ∧ K₀ ⊆ U₀ ∧ K₁ ⊆ U₁ ∧
                    ContMDiffOn (J I) (J I) ∞ S₀ U₀ ∧ ContMDiffOn (J I) (J I) ∞ S₁ U₁ ∧
                    (∀ z : K₀, S₀ z.val = (j₀ z).val) ∧ ∀ z : K₁, S₁ z.val = (j₁ z).val := by
  dsimp only
  obtain ⟨hH, _, hConnections⟩ :=
    exists_properMorse_transverse_connecting_orbits f hf hCompact hFinite hNondegenerate
  refine ⟨hH, ?_⟩
  intro p q b hpb hbq hAdjacent m n d hm hn hd hmn
  obtain ⟨B, W, Φ, e, j, hW, hΦ, hZero, hFlow, hAdd, hNonneg, _, hWide, hTrans, hFinite',
    _, _, _, _, _, hE, hJ, hIntersection⟩ :=
    hConnections p q b hpb hbq hAdjacent m n d hm hn hd hmn
  let := B.chartedSpace
  refine ⟨B, Φ, e, j, hTrans, hFinite', hIntersection, ?_⟩
  intro x hx hUnique K₀ K₁ hK₀ hK₁ hSub₀ hSub₁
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
  have hSheet₀ (z : M) (hz : z ∈ K₀) : f z = f x.val ∧ z ≠ x.val ∧
      Tendsto (fun t => Φ (z, t)) atBot (𝓝 p.val) := by
    obtain ⟨y, hy, rfl⟩ := hSub₀ hz
    refine ⟨y.property.trans x.property.symm, fun he => hy.2 (mem_singleton_iff.mpr (Subtype.ext he)), ?_⟩
    exact (show y ∈ {z | Tendsto (fun t => Φ (z.val, t)) atBot (𝓝 p.val)} from hE ▸ hy.1)
  have hSheet₁ (z : M) (hz : z ∈ K₁) : f z = f x.val ∧ z ≠ x.val ∧
      Tendsto (fun t => Φ (z, t)) atTop (𝓝 q.val) := by
    obtain ⟨y, hy, rfl⟩ := hSub₁ hz
    refine ⟨y.property.trans x.property.symm, fun he => hy.2 (mem_singleton_iff.mpr (Subtype.ext he)), ?_⟩
    exact (show y ∈ {z | Tendsto (fun t => Φ (z.val, t)) atTop (𝓝 q.val)} from hJ ▸ hy.1)
  exact exists_transported_compact_sheets_beyond_unique_morse_connection f hf W hW Φ hΦ hZero hFlow
    hAdd hNonneg hCompact hx' hUnique' hFinite hOnly hWide hK₀ hK₁ hSheet₀ hSheet₁

end

end Uniruledness.AbelianCover
