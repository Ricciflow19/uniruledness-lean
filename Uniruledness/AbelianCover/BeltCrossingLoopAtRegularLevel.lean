import Uniruledness.AbelianCover.IsolatedIndexOneBeltCrossingLoop
import Uniruledness.AbelianCover.RegularBandLevelTransport

/-! Move the local belt and the loop crossing it across a regular band. -/

namespace Uniruledness.AbelianCover

open Set Metric Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {ι M : Type} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (ι : Type) [Fintype ι] := 𝓘(ℝ, ι → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)
private abbrev Sphere (E : Type) [NormedAddCommGroup E] := sphere (0 : E) 1

/-- A belt chart and its crossing loop carried to a regular
level above the corresponding critical point. -/
def HasBeltCrossingLoopAtRegularLevel (f : M → ℝ) (p : M) (b : ℝ) : Prop :=
  let Q := morseTaylorMatrix (centeredMorseCoordinateFunction («I» := ι) f p) 0
  ∃ hQ : Q.IsSymm,
    let neg := morseNegativeEigenvalue Q hQ
    let E := EuclideanSpace ℝ {i : ι // neg i}
    let V := EuclideanSpace ℝ {i : ι // ¬ neg i}
    ∃ (s : ℝ) (hs : 0 < s) (e : OpenPartialHomeomorph M (E × V))
      (H : OpenPartialHomeomorph (E × Sphere V) {x : M // f x = f p + s})
      (D : M ≃ₘ^∞⟮J ι, J ι⟯ M) (hD : ∀ x, f x = f p + s ↔ f (D x) = b)
      (v : Sphere E) (w : Sphere V) (r rMax : ℝ),
      f p + s < b ∧ 0 < r ∧ r < rMax ∧ p ∈ e.source ∧ e p = 0 ∧
      H.source = ball (0 : E) rMax ×ˢ univ ∧
      (∀ z ∈ H.source, (H z).val = e.symm (positiveQuadraticMorseLevel s hs z).val) ∧
      let F := ambientDiffeomorphLevelHomeomorph f D hD
      let x := F (H (-r • v.val, w))
      ∃ γ : Path x x,
        (∀ t : I, t.val ≤ 1 / 2 → γ t = F (H ((r * (4 * t.val - 1)) • v.val, w))) ∧
        (∀ t : I, γ t ∈ range (fun q : Sphere V => F (H (0, q))) ↔ t.val = 1 / 4) ∧
        (3 < Fintype.card ι →
          (∃ loop : C(AddCircle (1 : ℝ), {x : M // f x = b}), IsClosedEmbedding loop ∧
            (∀ t : I, t.val ≤ 1 / 2 →
              loop (unitIntervalCircle t) = F (H ((r * (2 * t.val - 1 / 2)) • v.val, w))) ∧
            ∀ t : I, loop (unitIntervalCircle t) ∈ range (fun q : Sphere V => F (H (0, q))) ↔
              t.val = 1 / 4) ∧
          ∃ d : ℕ, Fintype.card ι = d + 1 ∧
            ∃ B : RegularLevelAtlas («I» := ι) f b d,
              letI := B.chartedSpace
              HasSmoothCircleCrossingBelt (F := Fin d → ℝ)
                (fun u : ℝ => F (H (u • v.val, w))) (range (fun q : Sphere V => F (H (0, q)))))

set_option maxHeartbeats 7500000 in
/-- Carry a belt-crossing loop to an upper level when
the critical point is the last one before that level. -/
theorem exists_belt_crossing_loop_at_later_regular_level
    (f : M → ℝ) (hf : ContMDiff (J ι) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J ι) R f p = 0}.Finite)
    {p : M} {a b : ℝ}
    (hLocal : HasIsolatedIndexOneBeltCrossingLoop (ι := ι) f p a b)
    (hReg : ∀ x, f x ∈ Ioc (f p) b → mfderiv (J ι) R f x ≠ 0) :
    HasBeltCrossingLoopAtRegularLevel (ι := ι) f p b := by
  obtain ⟨hQ, s, hs, e, H, v, w, r, rMax, _, hUpper, hr, hrMax, hp, hZero, hSource, _, hChart,
    γ, hLine, hBelt, hEmbedded⟩ := hLocal
  obtain ⟨D, hD⟩ := exists_ambientDiffeomorph_between_regular_levels f hf hCompact hFinite hUpper.le
    (fun x hx => hReg x ⟨(lt_add_of_pos_right (f p) hs).trans_le hx.1, hx.2⟩)
  let F := ambientDiffeomorphLevelHomeomorph f D hD
  refine ⟨hQ, s, hs, e, H, D, hD, v, w, r, rMax, hUpper, hr, hrMax, hp, hZero, hSource, hChart,
    γ.map F.continuous, fun t ht => congrArg F (hLine t ht), ?_, ?_⟩
  · intro t
    constructor
    · rintro ⟨q, hq⟩
      exact (hBelt t).mp ⟨q, F.injective hq⟩
    · intro he
      obtain ⟨q, hq⟩ := (hBelt t).mpr he
      exact ⟨q, congrArg F hq⟩
  · intro hDim
    obtain ⟨⟨g, hG, hLinear, hOnce⟩, d, hd, A, hSmooth⟩ := hEmbedded hDim
    let j : C({x : M // f x = f p + s}, {x : M // f x = b}) := ⟨F, F.continuous⟩
    refine ⟨⟨j.comp g, F.isClosedEmbedding.comp hG, fun t ht => congrArg F (hLinear t ht), ?_⟩, ?_⟩
    · intro t
      constructor
      · rintro ⟨q, hq⟩
        exact (hOnce t).mp ⟨q, F.injective hq⟩
      · intro he
        obtain ⟨q, hq⟩ := (hOnce t).mpr he
        exact ⟨q, congrArg F hq⟩
    · have hRb (x : M) (hx : f x = b) : mfderiv (J ι) R f x ≠ 0 := by
        apply hReg x
        rw [hx]
        exact ⟨(lt_add_of_pos_right _ hs).trans hUpper, le_rfl⟩
      obtain ⟨B⟩ := exists_regularLevelAtlas f b d hd hf hRb
      refine ⟨d, hd, B, ?_⟩
      let : ChartedSpace (Fin d → ℝ) {x : M // f x = f p + s} := A.chartedSpace
      let : ChartedSpace (Fin d → ℝ) {x : M // f x = b} := B.chartedSpace
      let : IsManifold (J (Fin d)) ∞ {x : M // f x = f p + s} := A.isManifold
      let : IsManifold (J (Fin d)) ∞ {x : M // f x = b} := B.isManifold
      let D' := A.ambientDiffeomorphToLevel B D hD
      have h := hSmooth.map_diffeomorph D'
      rw [← Set.range_comp] at h
      exact h

end

end Uniruledness.AbelianCover
