import Uniruledness.AbelianCover.MorseIndexOneBeltCrossingLoop
import Uniruledness.AbelianCover.MorseCriticalCellAttachment
import Uniruledness.AbelianCover.ProperMorseCriticalValuesOrderedByIndex

/-! A nondegenerate index-one critical point admits a nearby
belt-crossing loop if the incoming levels are path connected. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {ι M : Type} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (ι : Type) [Fintype ι] := 𝓘(ℝ, ι → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)
private abbrev Sphere (E : Type) [NormedAddCommGroup E] := sphere (0 : E) 1

/-- A local upper level with a loop that passes through
the specified critical point's belt sphere exactly once. -/
def HasIsolatedIndexOneBeltCrossingLoop (f : M → ℝ) (p : M) (a b : ℝ) : Prop :=
    let Q := morseTaylorMatrix (centeredMorseCoordinateFunction («I» := ι) f p) 0
    ∃ hQ : Q.IsSymm,
      let neg := morseNegativeEigenvalue Q hQ
      let E := EuclideanSpace ℝ {i : ι // neg i}
      let V := EuclideanSpace ℝ {i : ι // ¬ neg i}
      ∃ (s : ℝ) (hs : 0 < s) (e : OpenPartialHomeomorph M (E × V))
        (H : OpenPartialHomeomorph (E × Sphere V) {x : M // f x = f p + s})
        (v : Sphere E) (w : Sphere V) (r rMax : ℝ),
        a < f p - s ∧ f p + s < b ∧ 0 < r ∧ r < rMax ∧
        p ∈ e.source ∧ e p = 0 ∧ H.source = ball (0 : E) rMax ×ˢ univ ∧
        (∀ z, f z ∈ Icc (f p - s) (f p + s) → mfderiv (J ι) R f z = 0 → z = p) ∧
        (∀ z ∈ H.source, (H z).val = e.symm (positiveQuadraticMorseLevel s hs z).val) ∧
        ∃ γ : Path (H (-r • v.val, w)) (H (-r • v.val, w)),
          (∀ t : I, t.val ≤ 1 / 2 → γ t = H ((r * (4 * t.val - 1)) • v.val, w)) ∧
          (∀ t : I, γ t ∈ range (fun q : Sphere V => H (0, q)) ↔ t.val = 1 / 4) ∧
          (3 < Fintype.card ι →
            (∃ loop : C(AddCircle (1 : ℝ), {x : M // f x = f p + s}), IsClosedEmbedding loop ∧
              (∀ t : I, t.val ≤ 1 / 2 →
                loop (unitIntervalCircle t) = H ((r * (2 * t.val - 1 / 2)) • v.val, w)) ∧
              ∀ t : I, loop (unitIntervalCircle t) ∈ range (fun q : Sphere V => H (0, q)) ↔
                t.val = 1 / 4) ∧
            ∃ d : ℕ, Fintype.card ι = d + 1 ∧
              ∃ B : RegularLevelAtlas («I» := ι) f (f p + s) d,
                letI := B.chartedSpace
                HasSmoothCircleCrossingBelt (F := Fin d → ℝ)
                  (fun u : ℝ => H (u • v.val, w)) (range (fun q : Sphere V => H (0, q))))
set_option maxHeartbeats 12000000 in
/-- Isolate one index-one critical point and construct a
loop crossing its belt once in a nearby upper regular level. -/
theorem exists_isolated_index_one_belt_crossing_loop
    (f : M → ℝ) (hf : ContMDiff (J ι) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J ι) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (J ι) R f p = 0})
    (p : M) (hp : mfderiv (J ι) R f p = 0)
    (hMorse : IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := ι) f p) 0).det)
    (hIndex : morseCriticalIndex («I» := ι) f p = 1)
    {d : ℕ} (hDim : Fintype.card ι = d + 1) (hd : 1 < d)
    {a b : ℝ} (ha : a < f p) (hb : f p < b)
    (hPath : ∀ s ∈ Ioo a (f p), (∀ z, f z = s → mfderiv (J ι) R f z ≠ 0) →
      PathConnectedSpace {x : M // f x = s}) :
    HasIsolatedIndexOneBeltCrossingLoop (ι := ι) f p a b := by
  obtain ⟨hQ, e, hpE, hZero, he, hei, hHeight⟩ :=
    exists_manifoldSmoothMorseNormalForm_with_signature f p hf hp hMorse
  let Q := morseTaylorMatrix (centeredMorseCoordinateFunction («I» := ι) f p) 0
  let neg := morseNegativeEigenvalue Q hQ
  let E := EuclideanSpace ℝ {i : ι // neg i}
  let V := EuclideanSpace ℝ {i : ι // ¬ neg i}
  have hE : finrank ℝ E = 1 := (morseCriticalIndex_eq_finrank f p hQ).symm.trans hIndex
  have hDimSum : finrank ℝ E + finrank ℝ V = d + 1 := by
    change finrank ℝ (EuclideanSpace ℝ {i : ι // neg i}) +
      finrank ℝ (EuclideanSpace ℝ {i : ι // ¬ neg i}) = d + 1
    rw [finrank_euclideanSpace, finrank_euclideanSpace, ← Fintype.card_sum,
      Fintype.card_congr (Equiv.sumCompl neg), hDim]
  have hV : finrank ℝ V = d := by omega
  have hdS : d - 1 + 1 = d := by omega
  let : Fact (finrank ℝ E = 0 + 1) := ⟨hE⟩
  let : Fact (finrank ℝ V = d - 1 + 1) := ⟨hV.trans hdS.symm⟩
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hE]; decide)
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (hV.symm ▸ (Nat.zero_lt_of_lt hd))
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
  obtain ⟨w, hw⟩ := (NormedSpace.sphere_nonempty (E := V) (x := 0) (r := 1)).mpr zero_le_one
  have hTarget : (0 : E × V) ∈ e.target := hZero ▸ e.map_source hpE
  obtain ⟨radius, hRadius, hChart⟩ := Metric.isOpen_iff.mp e.open_target 0 hTarget
  obtain ⟨ε, hε, hOnly⟩ := exists_closed_height_interval_isolating_morse_critical_point f p hp hFinite hDistinct
  let δ := min ε (min (f p - a) (b - f p)) / 2
  have hδ : 0 < δ := half_pos (lt_min hε (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)))
  have hδa : a < f p - δ := by
    have h := (min_le_right ε _).trans (min_le_left (f p - a) (b - f p))
    dsimp [δ]
    linarith
  have hδb : f p + δ < b := by
    have h := (min_le_right ε _).trans (min_le_right (f p - a) (b - f p))
    dsimp [δ]
    linarith
  have hδε : δ ≤ ε := by dsimp [δ]; linarith [min_le_left ε (min (f p - a) (b - f p))]
  let s := min (δ / 2) (radius ^ 2 / 4)
  have hs : 0 < s := lt_min (half_pos hδ) (div_pos (sq_pos_of_pos hRadius) (by norm_num))
  have hsδ : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hRoom : s ≤ radius ^ 2 / 4 := min_le_right _ _
  have hW (x : M) (hx : f x ∈ Icc (f p - δ) (f p + δ)) (hc : mfderiv (J ι) R f x = 0) : x = p :=
    hOnly x ⟨by linarith [hx.1], by linarith [hx.2]⟩ hc
  have hRegL (x : M) (hx : f x = f p - s) (hc : mfderiv (J ι) R f x = 0) : False := by
    have heq := hW x ⟨by linarith, by linarith⟩ hc
    rw [heq] at hx
    linarith
  have hRegU (x : M) (hx : f x = f p + s) (hc : mfderiv (J ι) R f x = 0) : False := by
    have heq := hW x ⟨by linarith, by linarith⟩ hc
    rw [heq] at hx
    linarith
  obtain ⟨A⟩ := exists_regularLevelAtlas f (f p - s) d hDim hf hRegL
  obtain ⟨B⟩ := exists_regularLevelAtlas f (f p + s) d hDim hf hRegU
  have hLower : a < f p - s := by linarith
  have hUpper : f p + s < b := by linarith
  let : PathConnectedSpace {x : M // f x = f p - s} := hPath _ ⟨hLower, by linarith⟩ hRegL
  have hOuter : morseSurgeryRadius s (radius / 4) ≤ radius ^ 2 / 2 := by
    unfold morseSurgeryRadius
    nlinarith [sq_nonneg radius]
  have hCenter : e.symm 0 = p := hZero ▸ e.left_inv hpE
  obtain ⟨H, r, hr, hSrc, hH, _, γ, hLin, hBelt, hEmbedded⟩ :=
    exists_smooth_belt_crossing_circle_at_index_one_morse_transition (n := d - 1)
      f hf A B e he hei hHeight (r₁ := radius / 8) (r₂ := radius / 6) (r₃ := radius / 4)
      (show f p - s ∈ Ioo (f p - δ) (f p + δ) from ⟨by linarith, by linarith⟩)
      (show f p + s ∈ Ioo (f p - δ) (f p + δ) from ⟨by linarith, by linarith⟩)
      hs hRadius (by linarith) (by linarith) (by linarith) hOuter
      (by nlinarith [sq_pos_of_pos hRadius]) hChart (hCompact _ _)
      (fun x hx hNe hCrit => hNe ((hW x hx hCrit).trans hCenter.symm))
      ⟨v, hv⟩ ⟨w, hw⟩ (hV.symm ▸ hd)
  refine ⟨hQ, s, hs, e, H, ⟨v, hv⟩, ⟨w, hw⟩, r, radius / 6, hLower, hUpper,
    (show 0 < radius / 8 by linarith).trans hr.1, hr.2, hpE, hZero, hSrc,
    fun x hx => hW x ⟨by linarith [hx.1], by linarith [hx.2]⟩, hH, γ, hLin, hBelt, ?_⟩
  intro h
  obtain ⟨hTopological, hSmooth⟩ := hEmbedded (by omega)
  exact ⟨hTopological, d, hDim, B, hSmooth⟩

end

end Uniruledness.AbelianCover
