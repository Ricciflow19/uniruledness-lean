import Uniruledness.AbelianCover.IndexTwoMorsePairSequentialSurgery
import Uniruledness.AbelianCover.HeightChangeAtRegularLevels
import Uniruledness.AbelianCover.RegularBandLevelTransport

/-! Compare the sequential surgery for an actual adjacent index-two
pair with the original levels outside the coalescing window. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ
private abbrev L := J (Fin 6 → ℝ)
private abbrev W := J (Euc 6)
private abbrev levCoordinates := (EuclideanSpace.equiv (Fin 6) ℝ).symm

variable {I M : Type} [Fintype I] [DecidableEq I] [TopologicalSpace M] [T2Space M]
  [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  [NormalSpace M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- A perturbation moving only values within a height window leaves
all lower sublevels, upper superlevels and exterior fibers equal. -/
theorem height_tails_eq_of_perturbation_in_window {X : Type} {f g : X → ℝ}
    {K : Set X} {l u : ℝ} (hEq : EqOn g f Kᶜ)
    (hF : MapsTo f K (Ioo l u)) (hG : MapsTo g K (Ioo l u)) :
    (∀ a ≤ l, f ⁻¹' Iic a = g ⁻¹' Iic a) ∧ (∀ a ≥ u, f ⁻¹' Ici a = g ⁻¹' Ici a) ∧
    ∀ a ∉ Ioo l u, ∀ x, f x = a ↔ g x = a := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    ext x
    by_cases hx : x ∈ K
    · change f x ≤ a ↔ g x ≤ a
      exact ⟨fun h => ((ha.trans_lt (hF hx).1).not_ge h).elim,
        fun h => ((ha.trans_lt (hG hx).1).not_ge h).elim⟩
    · change f x ≤ a ↔ g x ≤ a
      rw [hEq hx]
  · intro a ha
    ext x
    by_cases hx : x ∈ K
    · change a ≤ f x ↔ a ≤ g x
      exact ⟨fun h => (((hF hx).2.trans_le ha).not_ge h).elim,
        fun h => (((hG hx).2.trans_le ha).not_ge h).elim⟩
    · change a ≤ f x ↔ a ≤ g x
      rw [hEq hx]
  · intro a ha x
    by_cases hx : x ∈ K
    · exact ⟨fun h => (ha (h ▸ hF hx)).elim, fun h => (ha (h ▸ hG hx)).elim⟩
    · rw [hEq hx]

set_option maxHeartbeats 26200000 in
set_option synthInstance.maxHeartbeats 300000 in
/-- For an adjacent index-two pair, the sequential framed surgery
compares the original levels just outside the coalescing window.
The lower sublevels and upper superlevels there are preserved
exactly by the perturbation. -/
theorem exists_relative_sequential_level_surgery_of_adjacent_index_two_pair
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFin : {x | mfderiv (J (I → ℝ)) R f x = 0}.Finite)
    (hInj : InjOn f {x | mfderiv (J (I → ℝ)) R f x = 0})
    (hMorse : ∀ x, mfderiv (J (I → ℝ)) R f x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x) 0).det)
    (hDim : Fintype.card I = 7)
    {p q : {x : M // mfderiv (J (I → ℝ)) R f x = 0}}
    (hpq : f p.val < f q.val)
    (hAdjacent : ∀ x : {x : M // mfderiv (J (I → ℝ)) R f x = 0}, f x.val ∉ Ioo (f p.val) (f q.val))
    (hpIndex : morseCriticalIndex (I := I) f p.val = 2)
    (hqIndex : morseCriticalIndex (I := I) f q.val = 2) :
    ∃ ε > 0, ∃ g : M → ℝ,
      let c := f p.val
      let l := c - ε
      let u := f q.val + ε / 2
      let δ := min 1 (min ε (u - c))
      ContMDiff (J (I → ℝ)) R ∞ g ∧
      (∀ a ≤ l, f ⁻¹' Iic a = g ⁻¹' Iic a) ∧ (∀ a ≥ u, f ⁻¹' Ici a = g ⁻¹' Ici a) ∧
      (∀ a ∉ Ioo l u, ∀ x, f x = a ↔ g x = a) ∧
      (∀ (x : {z : M // mfderiv (J (I → ℝ)) R f z = 0}), x ≠ q → g x.val = f x.val) ∧
      (∀ (x : {z : M // mfderiv (J (I → ℝ)) R f z = 0}),
        morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g x.val) 0 =
          morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x.val) 0) ∧
      HasIndexTwoMorsePairSequentialSurgery (I := I) g (fun i : Bool => if i then q.val else p.val) c δ ∧
      ∃ (A₀ : RegularLevelAtlas (I := I) f l 6) (B₀ : RegularLevelAtlas (I := I) f u 6),
        letI := A₀.chartedSpace
        letI := B₀.chartedSpace
        ∀ t ∈ Ioo 0 δ, ∀ (A : RegularLevelAtlas (I := I) g (c - t) 6)
          (B : RegularLevelAtlas (I := I) g (c + t) 6),
          let X := {x // g x = c - t}
          let Y := {x // g x = c + t}
          letI := A.chartedSpace
          letI := B.chartedSpace
          letI := realLinearChartedSpace (M := X) levCoordinates
          letI := realLinearChartedSpace (M := Y) levCoordinates
          Nonempty ({x // f x = l} ≃ₘ^∞⟮L, W⟯ X) ∧
          Nonempty (Y ≃ₘ^∞⟮W, L⟯ {x // f x = u}) := by
  obtain ⟨ε, hε, g, hg, hCg, hgP, hgQ, hgCrit, hgOther, hgHess, hWindow, ⟨K, _, hEq, hF, hG⟩, hS⟩ :=
    exists_common_level_surgery_of_adjacent_index_two_pair_in_window f hf hCompact hFin hInj hMorse
      hDim hpq hAdjacent hpIndex hqIndex
  let c := f p.val
  let l := c - ε
  let u := f q.val + ε / 2
  let δ := min 1 (min ε (u - c))
  have hl : l < c := sub_lt_self _ hε
  have hu : f q.val < u := lt_add_of_pos_right _ (half_pos hε)
  have hc : c < u := hpq.trans hu
  have hOuter (a : ℝ) (ha : a = l ∨ a = u) (x : M) (hx : f x = a) :
      mfderiv (J (I → ℝ)) R f x ≠ 0 := by
    intro hxC
    have hB : f x ∈ Icc (f p.val - ε) (f q.val + ε) := by
      rw [hx]
      rcases ha with rfl | rfl
      · exact ⟨le_rfl, by dsimp [l, c]; linarith⟩
      · exact ⟨hl.le.trans hc.le, by dsimp [u]; linarith⟩
    rcases hWindow x hxC hB with rfl | rfl
    · rcases ha with h | h
      · exact hl.ne (h.symm.trans hx.symm)
      · exact hc.ne (hx.trans h)
    · rcases ha with h | h
      · exact (hl.trans hpq).ne (h.symm.trans hx.symm)
      · exact hu.ne (hx.trans h)
  have hGcrit (x : M) (hx : g x ∈ Icc l u) (hxc : mfderiv (J (I → ℝ)) R g x = 0) :
      g x = c := by
    have hxc' : mfderiv (J (I → ℝ)) R f x = 0 :=
      show x ∈ {x | mfderiv (J (I → ℝ)) R f x = 0} from hgCrit ▸ hxc
    by_cases he : x = q.val
    · exact he.symm ▸ hgQ
    · have hEqX := hgOther ⟨x, hxc'⟩ (fun h => he (congrArg Subtype.val h))
      have hXF : f x ∈ Icc (f p.val - ε) (f q.val + ε) := by
        rw [← hEqX]
        exact ⟨hx.1, hx.2.trans (by dsimp [u]; linarith)⟩
      exact ((hWindow x hxc' hXF).resolve_right he).symm ▸ hgP
  have hGl (x : M) (hx : g x = l) : mfderiv (J (I → ℝ)) R g x ≠ 0 :=
    fun h => hl.ne (hx.symm.trans (hGcrit x (hx.symm ▸ ⟨le_rfl, hl.le.trans hc.le⟩) h))
  have hGu (x : M) (hx : g x = u) : mfderiv (J (I → ℝ)) R g x ≠ 0 :=
    fun h => hc.ne (hGcrit x (hx.symm ▸ ⟨hl.le.trans hc.le, le_rfl⟩) h |>.symm.trans hx)
  obtain ⟨hLower, hUpper, hLevel⟩ := height_tails_eq_of_perturbation_in_window hEq hF hG
  obtain ⟨A₀⟩ := exists_regularLevelAtlas f l 6 hDim hf (hOuter l (Or.inl rfl))
  obtain ⟨B₀⟩ := exists_regularLevelAtlas f u 6 hDim hf (hOuter u (Or.inr rfl))
  obtain ⟨A₁⟩ := exists_regularLevelAtlas g l 6 hDim hg hGl
  obtain ⟨B₁⟩ := exists_regularLevelAtlas g u 6 hDim hg hGu
  refine ⟨ε, hε, g, hg, hLower, hUpper, hLevel, hgOther, hgHess,
    hS.exists_framedPairCover.exists_sequentialSurgery hCg, A₀, B₀, ?_⟩
  let := A₀.chartedSpace
  let := B₀.chartedSpace
  intro t ht A B X Y
  let := A.chartedSpace
  let := A.isManifold
  let := B.chartedSpace
  let := B.isManifold
  let := realLinearChartedSpace (M := X) levCoordinates
  let := realLinearChartedSpace (M := Y) levCoordinates
  have hδl : δ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hδu : δ ≤ u - c := (min_le_right _ _).trans (min_le_right _ _)
  have htL : l ≤ c - t := by dsimp [l]; linarith [ht.2.trans_le hδl]
  have htU : c + t ≤ u := by linarith [ht.2.trans_le hδu]
  have hFinG : {x | mfderiv (J (I → ℝ)) R g x = 0}.Finite := hgCrit.symm ▸ hFin
  have htPos : 0 < t := ht.1
  have hRegL (x : M) (hx : g x ∈ Icc l (c - t)) : mfderiv (J (I → ℝ)) R g x ≠ 0 := by
    intro hxc
    have h := hGcrit x ⟨hx.1, hx.2.trans ((sub_le_self c htPos.le).trans hc.le)⟩ hxc
    exact (sub_lt_self c htPos).not_ge (h ▸ hx.2)
  have hRegU (x : M) (hx : g x ∈ Icc (c + t) u) : mfderiv (J (I → ℝ)) R g x ≠ 0 := by
    intro hxc
    have h := hGcrit x ⟨(hl.le.trans (le_add_of_nonneg_right htPos.le)).trans hx.1, hx.2⟩ hxc
    exact (lt_add_of_pos_right c htPos).not_ge (h ▸ hx.1)
  obtain ⟨D₀, hD₀⟩ := exists_ambientDiffeomorph_between_regular_levels g hg hCg hFinG htL hRegL
  obtain ⟨D₁, hD₁⟩ := exists_ambientDiffeomorph_between_regular_levels g hg hCg hFinG htU hRegU
  let := A₁.chartedSpace
  let := B₁.chartedSpace
  let L₀ := A₀.diffeomorphOfSameLevel A₁ (hLevel l (fun h => (lt_irrefl l) h.1))
  let R₀ := B₀.diffeomorphOfSameLevel B₁ (hLevel u (fun h => (lt_irrefl u) h.2))
  let L₁ := A₁.ambientDiffeomorphToLevel A D₀ hD₀
  let R₁ := B.ambientDiffeomorphToLevel B₁ D₁ hD₁
  let DX := diffeomorphToRealLinearChartedSpace (M := X) (n := ∞) levCoordinates
  let DY := diffeomorphToRealLinearChartedSpace (M := Y) (n := ∞) levCoordinates
  exact ⟨⟨(L₀.trans L₁).trans DX⟩, ⟨(DY.symm.trans R₁).trans R₀.symm⟩⟩

end

end Uniruledness.AbelianCover
