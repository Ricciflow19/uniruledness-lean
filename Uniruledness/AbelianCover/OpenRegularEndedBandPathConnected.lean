import Uniruledness.AbelianCover.LowerMorseBandPathConnected

/-! Removing two regular boundary levels of a compact
path connected band preserves path connectedness. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {ι M : Type} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (ι : Type*) [Fintype ι] := 𝓘(ℝ, ι → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 9200000 in
/-- The open interior of a path connected compact Morse
band with regular end levels is path connected. -/
theorem isPathConnected_open_height_band_of_regular_closed_band
    (f : M → ℝ) (hf : ContMDiff (J ι) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J ι) R f p = 0}.Finite)
    {a b : ℝ} (hab : a < b)
    (hRegA : ∀ x, f x = a → mfderiv (J ι) R f x ≠ 0)
    (hRegB : ∀ x, f x = b → mfderiv (J ι) R f x ≠ 0)
    (hPath : PathConnectedSpace (f ⁻¹' Icc a b)) :
    IsPathConnected (f ⁻¹' Ioo a b) := by
  let K := f ⁻¹' Icc a b
  let O := f ⁻¹' Ioo a b
  letI : PathConnectedSpace K := hPath
  obtain ⟨δa, hδa, hWa⟩ := exists_closed_regular_height_window f hFinite a hRegA
  obtain ⟨δb, hδb, hWb⟩ := exists_closed_regular_height_window f hFinite b hRegB
  let δ := min (min δa δb / 3) ((b - a) / 6)
  have hδ : 0 < δ := lt_min (div_pos (lt_min hδa hδb) (by norm_num))
    (div_pos (sub_pos.mpr hab) (by norm_num))
  have hδa' : 3 * δ ≤ δa := by
    have h := min_le_left (min δa δb / 3) ((b - a) / 6)
    dsimp [δ]
    linarith [min_le_left δa δb]
  have hδb' : 3 * δ ≤ δb := by
    have h := min_le_left (min δa δb / 3) ((b - a) / 6)
    dsimp [δ]
    linarith [min_le_right δa δb]
  have hδab : 6 * δ ≤ b - a := by
    have h := min_le_right (min δa δb / 3) ((b - a) / 6)
    dsimp [δ]
    linarith
  have hRetract (ε : ℝ) (hε : 0 < ε) (hεδ : ε ≤ δ) :
      ∃ (G : C(K, O)), ∀ x : O, f x.val ∈ Icc (a + ε) (b - ε) →
        G ⟨x.val, Ioo_subset_Icc_self x.property⟩ = x := by
    let l := a + ε
    let u := b - ε
    let s := 2 * ε
    have hSep : l + s ≤ u - s := by dsimp [l, u, s]; linarith
    have hK' : K = f ⁻¹' Icc (l - ε) (u + ε) := by
      rw [show l - ε = a by dsimp [l]; ring, show u + ε = b by dsimp [u]; ring]
    have hR (x : M) (hx : f x ∈ Icc (l - s) (l + s) ∪ Icc (u - s) (u + s)) :
        mfderiv (J ι) R f x ≠ 0 := by
      rcases hx with h | h
      · exact hWa x ⟨by dsimp [l, s] at h; linarith [h.1],
          by dsimp [l, s] at h; linarith [h.2]⟩
      · exact hWb x ⟨by dsimp [u, s] at h; linarith [h.1],
          by dsimp [u, s] at h; linarith [h.2]⟩
    obtain ⟨r, hr⟩ := exists_height_band_retraction_of_regular_end_windows f hf
      (by dsimp [l, u]; linarith) hε (by dsimp [s]; linarith) (hCompact _ _) hR hSep
    let j : C(↥(f ⁻¹' Icc l u), O) :=
      ⟨fun x => ⟨x.val, ⟨by linarith [x.property.1], by linarith [x.property.2]⟩⟩,
        continuous_subtype_val.subtype_mk _⟩
    let i : C(K, ↥(f ⁻¹' Icc (l - ε) (u + ε))) :=
      ⟨Set.inclusion (le_of_eq hK'), continuous_inclusion _⟩
    refine ⟨j.comp (r.comp i), fun x hx => ?_⟩
    let x' : ↥(f ⁻¹' Icc l u) := ⟨x.val, hx⟩
    have he : i ⟨x.val, Ioo_subset_Icc_self x.property⟩ = ⟨x'.val, by
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩ := Subtype.ext rfl
    change j (r (i ⟨x.val, Ioo_subset_Icc_self x.property⟩)) = x
    rw [he, hr]
    rfl
  apply isPathConnected_iff_pathConnectedSpace.mpr
  constructor
  · obtain ⟨G, _⟩ := hRetract δ hδ le_rfl
    exact ⟨G (Classical.choice (inferInstance : Nonempty K))⟩
  · intro x y
    let ε := min δ (min (min (f x.val - a) (b - f x.val)) (min (f y.val - a) (b - f y.val)))
    have hε : 0 < ε := lt_min hδ (lt_min
      (lt_min (sub_pos.mpr x.property.1) (sub_pos.mpr x.property.2))
      (lt_min (sub_pos.mpr y.property.1) (sub_pos.mpr y.property.2)))
    obtain ⟨G, hG⟩ := hRetract ε hε (min_le_left _ _)
    let xK : K := ⟨x.val, Ioo_subset_Icc_self x.property⟩
    let yK : K := ⟨y.val, Ioo_subset_Icc_self y.property⟩
    have hx : f x.val ∈ Icc (a + ε) (b - ε) := by
      have h : ε ≤ min (f x.val - a) (b - f x.val) :=
        (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨by linarith [h.trans (min_le_left (f x.val - a) (b - f x.val))],
        by linarith [h.trans (min_le_right (f x.val - a) (b - f x.val))]⟩
    have hy : f y.val ∈ Icc (a + ε) (b - ε) := by
      have h : ε ≤ min (f y.val - a) (b - f y.val) :=
        (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [h.trans (min_le_left (f y.val - a) (b - f y.val))],
        by linarith [h.trans (min_le_right (f y.val - a) (b - f y.val))]⟩
    exact ⟨((PathConnectedSpace.somePath xK yK).map G.continuous).cast (hG x hx).symm (hG y hy).symm⟩

end

end Uniruledness.AbelianCover
