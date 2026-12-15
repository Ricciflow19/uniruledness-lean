import Uniruledness.AbelianCover.MorseCollarTransition
import Uniruledness.AbelianCover.MorseLevelPieces

/-! The lower surgery tube and upper handle joined by the exterior Morse flow. -/

namespace Uniruledness.AbelianCover

open Metric Set
open scoped ContDiff Manifold

noncomputable section

variable {I M E V : Type*} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (F : Type*) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Model (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev LevelModel (d : ℕ) := Model (Fin d → ℝ)

/-- The total squared Morse radius at a level distance (t) from the
critical point, in terms of the disk radius of the handle coordinates. -/
def morseSurgeryRadius (t r : ℝ) : ℝ := t + 2 * r ^ 2

theorem morseSurgeryRadius_strictMonoOn (t : ℝ) :
    StrictMonoOn (morseSurgeryRadius t) (Ici 0) := by
  intro s hs r hr h
  have hSq := (sq_lt_sq₀ hs hr).mpr h
  unfold morseSurgeryRadius
  linarith

set_option maxHeartbeats 7400000 in
/-- Across one Morse critical value, the lower and upper chart pieces
meet the exterior flow by the exact sphere exchange at every radius
of their overlap. -/
theorem exists_morseSurgeryTransition_asymmetric (f : M → ℝ)
    (hf : ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ f) {c t : ℝ} {d : ℕ}
    (A : RegularLevelAtlas (I := I) f (c - t) d) (B : RegularLevelAtlas (I := I) f (c + t) d)
    (e : OpenPartialHomeomorph M (E × V))
    (he : ContMDiffOn (Model (I → ℝ)) (Model (E × V)) ∞ e e.source)
    (hei : ContMDiffOn (Model (E × V)) (Model (I → ℝ)) ∞ e.symm e.target)
    (hHeight : ∀ x ∈ e.source, f x = c + quadraticMorseFunction (e x))
    {l u r₀ r₁ r₂ r₃ εInner εOuter Rmax : ℝ}
    (ha : c - t ∈ Ioo l u) (hb : c + t ∈ Ioo l u)
    (ht : 0 < t) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (h12 : r₁ < r₂) (h23 : r₂ < r₃) (hεInner : 0 < εInner) (hεOuter : 0 < εOuter)
    (hBand : morseSurgeryRadius t r₂ < morseSurgeryRadius t r₁ + εOuter)
    (hR : morseSurgeryRadius t r₁ + εOuter < Rmax)
    (hOuter : morseSurgeryRadius t r₃ ≤ Rmax) (hMax : Rmax < r₀ ^ 2)
    (hChart : ball (0 : E × V) r₀ ⊆ e.target)
    (hSafe : ∀ h ∈ Icc l u, |h - c| < morseSurgeryRadius t r₁ - εInner)
    (hComp : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → x ≠ e.symm 0 →
      mfderiv (Model (I → ℝ)) (Model ℝ) f x ≠ 0)
    (p₀ : Sphere E) (q₀ : Sphere V) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    ∃ ρ : M → ℝ, ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ ρ ∧
      ∃ (T : OpenPartialHomeomorph (Sphere E × V) {x // f x = c - t})
        (H : OpenPartialHomeomorph (E × Sphere V) {x // f x = c + t}),
        T.source = univ ×ˢ ball (0 : V) r₃ ∧ T.target = {x | ρ x.1 < morseSurgeryRadius t r₃} ∧
        H.source = ball (0 : E) r₂ ×ˢ univ ∧ H.target = {x | ρ x.1 < morseSurgeryRadius t r₂} ∧
        ContMDiffOn ((𝓡 m).prod (Model V)) (LevelModel d) ∞ T T.source ∧
        ContMDiffOn (LevelModel d) ((𝓡 m).prod (Model V)) ∞ T.symm T.target ∧
        ContMDiffOn ((Model E).prod (𝓡 n)) (LevelModel d) ∞ H H.source ∧
        ContMDiffOn (LevelModel d) ((Model E).prod (𝓡 n)) ∞ H.symm H.target ∧
        (∀ z ∈ T.source, ρ (T z).1 = morseSurgeryRadius t ‖z.2‖) ∧
        (∀ z ∈ H.source, ρ (H z).1 = morseSurgeryRadius t ‖z.1‖) ∧
        (∀ z ∈ T.source, (T z).1 = e.symm (negativeQuadraticMorseLevel t ht z).1) ∧
        (∀ z ∈ H.source, (H z).1 = e.symm (positiveQuadraticMorseLevel t ht z).1) ∧
        ∃ D : M ≃ₘ^∞⟮Model (I → ℝ), Model (I → ℝ)⟯ M,
          (∀ x, f x = c - t ∧ morseSurgeryRadius t r₁ < ρ x ↔
            f (D x) = c + t ∧ morseSurgeryRadius t r₁ < ρ (D x)) ∧
          ∀ r ∈ Ioo r₁ r₂, ∀ (p : Sphere E) (q : Sphere V),
            D (T (p, r • (q : V))).1 = (H (r • (p : E), q)).1 := by
  let := A.chartedSpace
  let := B.chartedSpace
  have hr₂ := hr₁.trans h12
  have hr₃ := hr₂.trans h23
  have hMono := morseSurgeryRadius_strictMonoOn t
  have hR₂ : morseSurgeryRadius t r₂ ≤ Rmax := (hBand.trans hR).le
  obtain ⟨ρ, hρ, hExact, hInside, D, hExterior, hCollar⟩ :=
    exists_morseCollar_ambientDiffeomorph_asymmetric f hf e he hei hHeight ha hb hr₀ hεInner hεOuter hR hMax
      hChart hSafe hComp hRegular
  obtain ⟨T, hTS, hTT, hT, hTi, hTE⟩ :=
    exists_negativeMorseLevelPiece (m := m) A e he hei hHeight ρ ht hr₀ hr₃ hMax hOuter hChart hExact hInside p₀
  obtain ⟨H, hHS, hHT, hH, hHi, hHE⟩ :=
    exists_positiveMorseLevelPiece (n := n) B e he hei hHeight ρ ht hr₀ hr₂ hMax hR₂ hChart hExact hInside q₀
  have hRadT (z : Sphere E × V) (hz : z ∈ T.source) :
      ρ (T z).1 = morseSurgeryRadius t ‖z.2‖ := by
    have hBelow : ρ (T z).1 < morseSurgeryRadius t r₃ := by
      have hx := T.map_source hz
      rwa [hTT] at hx
    have hEq := (hInside (T z).1 (hBelow.trans_le hOuter)).2
    have hCoord : e (T z).1 = (negativeQuadraticMorseLevel t ht z).1 := by
      rw [hTE z hz]
      exact e.right_inv (quadraticMorseClosedRadius_subset_ball hr₀ hMax
        (show quadraticMorseSquaredRadius (negativeQuadraticMorseLevel t ht z).1 ≤ Rmax from by
          rw [show quadraticMorseSquaredRadius (negativeQuadraticMorseLevel t ht z).1 = _ from
            negativeQuadraticMorseLevel_radius t ht z]
          have hzNorm : ‖z.2‖ < r₃ := by
            rw [hTS] at hz
            exact mem_ball_zero_iff.mp hz.2
          exact (hMono (norm_nonneg _) hr₃.le hzNorm).le.trans hOuter)
        |> hChart)
    rw [hEq, hCoord]
    exact negativeQuadraticMorseLevel_radius t ht z
  have hRadH (z : E × Sphere V) (hz : z ∈ H.source) :
      ρ (H z).1 = morseSurgeryRadius t ‖z.1‖ := by
    have hBelow : ρ (H z).1 < morseSurgeryRadius t r₂ := by
      have hx := H.map_source hz
      rwa [hHT] at hx
    have hEq := (hInside (H z).1 (hBelow.trans_le hR₂)).2
    have hCoord : e (H z).1 = (positiveQuadraticMorseLevel t ht z).1 := by
      rw [hHE z hz]
      apply e.right_inv
      apply hChart (quadraticMorseClosedRadius_subset_ball hr₀ hMax ?_)
      change quadraticMorseSquaredRadius (positiveQuadraticMorseLevel t ht z).1 ≤ Rmax
      rw [show quadraticMorseSquaredRadius (positiveQuadraticMorseLevel t ht z).1 = _ from
        positiveQuadraticMorseLevel_radius t ht z]
      have hzNorm : ‖z.1‖ < r₂ := by
        rw [hHS] at hz
        exact mem_ball_zero_iff.mp hz.1
      exact (hMono (norm_nonneg _) hr₂.le hzNorm).le.trans hR₂
    rw [hEq, hCoord]
    exact positiveQuadraticMorseLevel_radius t ht z
  refine ⟨ρ, hρ, T, H, hTS, hTT, hHS, hHT, hT, hTi, hH, hHi, hRadT, hRadH, hTE, hHE, D, hExterior, ?_⟩
  intro r hr p q
  have hr' := hr₁.trans hr.1
  have hQ : ‖r • (q : V)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr', mem_sphere_zero_iff_norm.mp q.2, mul_one]
  have hP : ‖r • (p : E)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr', mem_sphere_zero_iff_norm.mp p.2, mul_one]
  have hTz : (p, r • (q : V)) ∈ T.source := by
    rw [hTS]
    exact ⟨mem_univ _, mem_ball_zero_iff.mpr (hQ.trans_lt (hr.2.trans h23))⟩
  have hHz : (r • (p : E), q) ∈ H.source := by
    rw [hHS]
    exact ⟨mem_ball_zero_iff.mpr (hP.trans_lt hr.2), mem_univ _⟩
  have hRIn : morseSurgeryRadius t r ∈ Ioo (morseSurgeryRadius t r₁ - εInner) (morseSurgeryRadius t r₁ + εOuter) :=
    ⟨(sub_lt_self _ hεInner).trans (hMono hr₁.le hr'.le hr.1),
      (hMono hr'.le hr₂.le hr.2).trans hBand⟩
  have hMatch := hCollar (morseSurgeryRadius t r) hRIn p q
  rw [show c - t - c = -t by ring, show c + t - c = t by ring] at hMatch
  rw [hTE _ hTz, hHE _ hHz, ← quadraticMorseCollarPath_negative ht hr',
    ← quadraticMorseCollarPath_positive ht hr']
  exact hMatch


/-- The standard Morse transition with equal collar widths on both sides. -/
theorem exists_morseSurgeryTransition (f : M → ℝ)
    (hf : ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ f) {c t : ℝ} {d : ℕ}
    (A : RegularLevelAtlas (I := I) f (c - t) d) (B : RegularLevelAtlas (I := I) f (c + t) d)
    (e : OpenPartialHomeomorph M (E × V))
    (he : ContMDiffOn (Model (I → ℝ)) (Model (E × V)) ∞ e e.source)
    (hei : ContMDiffOn (Model (E × V)) (Model (I → ℝ)) ∞ e.symm e.target)
    (hHeight : ∀ x ∈ e.source, f x = c + quadraticMorseFunction (e x))
    {l u r₀ r₁ r₂ r₃ ε Rmax : ℝ}
    (ha : c - t ∈ Ioo l u) (hb : c + t ∈ Ioo l u)
    (ht : 0 < t) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (h12 : r₁ < r₂) (h23 : r₂ < r₃) (hε : 0 < ε)
    (hBand : morseSurgeryRadius t r₂ < morseSurgeryRadius t r₁ + ε)
    (hR : morseSurgeryRadius t r₁ + ε < Rmax)
    (hOuter : morseSurgeryRadius t r₃ ≤ Rmax) (hMax : Rmax < r₀ ^ 2)
    (hChart : ball (0 : E × V) r₀ ⊆ e.target)
    (hSafe : ∀ h ∈ Icc l u, |h - c| < morseSurgeryRadius t r₁ - ε)
    (hComp : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → x ≠ e.symm 0 →
      mfderiv (Model (I → ℝ)) (Model ℝ) f x ≠ 0)
    (p₀ : Sphere E) (q₀ : Sphere V) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    ∃ ρ : M → ℝ, ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ ρ ∧
      ∃ (T : OpenPartialHomeomorph (Sphere E × V) {x // f x = c - t})
        (H : OpenPartialHomeomorph (E × Sphere V) {x // f x = c + t}),
        T.source = univ ×ˢ ball (0 : V) r₃ ∧ T.target = {x | ρ x.1 < morseSurgeryRadius t r₃} ∧
        H.source = ball (0 : E) r₂ ×ˢ univ ∧ H.target = {x | ρ x.1 < morseSurgeryRadius t r₂} ∧
        ContMDiffOn ((𝓡 m).prod (Model V)) (LevelModel d) ∞ T T.source ∧
        ContMDiffOn (LevelModel d) ((𝓡 m).prod (Model V)) ∞ T.symm T.target ∧
        ContMDiffOn ((Model E).prod (𝓡 n)) (LevelModel d) ∞ H H.source ∧
        ContMDiffOn (LevelModel d) ((Model E).prod (𝓡 n)) ∞ H.symm H.target ∧
        (∀ z ∈ T.source, ρ (T z).1 = morseSurgeryRadius t ‖z.2‖) ∧
        (∀ z ∈ H.source, ρ (H z).1 = morseSurgeryRadius t ‖z.1‖) ∧
        ∃ D : M ≃ₘ^∞⟮Model (I → ℝ), Model (I → ℝ)⟯ M,
          (∀ x, f x = c - t ∧ morseSurgeryRadius t r₁ < ρ x ↔
            f (D x) = c + t ∧ morseSurgeryRadius t r₁ < ρ (D x)) ∧
          ∀ r ∈ Ioo r₁ r₂, ∀ (p : Sphere E) (q : Sphere V),
            D (T (p, r • (q : V))).1 = (H (r • (p : E), q)).1 := by
  obtain ⟨ρ, hρ, T, H, hTS, hTT, hHS, hHT, hT, hTi, hH, hHi, hRadT, hRadH, _, _, hD⟩ :=
    exists_morseSurgeryTransition_asymmetric (m := m) (n := n) f hf A B e he hei hHeight ha hb ht hr₀ hr₁ h12 h23 hε hε
      hBand hR hOuter hMax hChart hSafe hComp hRegular p₀ q₀
  exact ⟨ρ, hρ, T, H, hTS, hTT, hHS, hHT, hT, hTi, hH, hHi, hRadT, hRadH, hD⟩

set_option maxHeartbeats 4500000 in
/-- Any two positive radii strictly inside a Morse chart determine a
transition between the specified regular levels. The exterior flow
uses a narrower compact band around those levels. -/
theorem exists_morseSurgeryTransition_of_room (f : M → ℝ)
    (hf : ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ f) {c t : ℝ} {d : ℕ}
    (A : RegularLevelAtlas (I := I) f (c - t) d) (B : RegularLevelAtlas (I := I) f (c + t) d)
    (e : OpenPartialHomeomorph M (E × V))
    (he : ContMDiffOn (Model (I → ℝ)) (Model (E × V)) ∞ e e.source)
    (hei : ContMDiffOn (Model (E × V)) (Model (I → ℝ)) ∞ e.symm e.target)
    (hHeight : ∀ x ∈ e.source, f x = c + quadraticMorseFunction (e x))
    {l u r₀ r₁ r₂ r₃ Rmax : ℝ}
    (ha : c - t ∈ Ioo l u) (hb : c + t ∈ Ioo l u)
    (ht : 0 < t) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hOuter : morseSurgeryRadius t r₃ ≤ Rmax) (hMax : Rmax < r₀ ^ 2)
    (hChart : ball (0 : E × V) r₀ ⊆ e.target)
    (hComp : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → x ≠ e.symm 0 →
      mfderiv (Model (I → ℝ)) (Model ℝ) f x ≠ 0)
    (p₀ : Sphere E) (q₀ : Sphere V) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    ∃ ρ : M → ℝ, ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ ρ ∧
      ∃ (T : OpenPartialHomeomorph (Sphere E × V) {x // f x = c - t})
        (H : OpenPartialHomeomorph (E × Sphere V) {x // f x = c + t}),
        T.source = univ ×ˢ ball (0 : V) r₃ ∧ T.target = {x | ρ x.1 < morseSurgeryRadius t r₃} ∧
        H.source = ball (0 : E) r₂ ×ˢ univ ∧ H.target = {x | ρ x.1 < morseSurgeryRadius t r₂} ∧
        ContMDiffOn ((𝓡 m).prod (Model V)) (LevelModel d) ∞ T T.source ∧
        ContMDiffOn (LevelModel d) ((𝓡 m).prod (Model V)) ∞ T.symm T.target ∧
        ContMDiffOn ((Model E).prod (𝓡 n)) (LevelModel d) ∞ H H.source ∧
        ContMDiffOn (LevelModel d) ((Model E).prod (𝓡 n)) ∞ H.symm H.target ∧
        (∀ z ∈ T.source, ρ (T z).1 = morseSurgeryRadius t ‖z.2‖) ∧
        (∀ z ∈ H.source, ρ (H z).1 = morseSurgeryRadius t ‖z.1‖) ∧
        (∀ z ∈ T.source, (T z).1 = e.symm (negativeQuadraticMorseLevel t ht z).1) ∧
        (∀ z ∈ H.source, (H z).1 = e.symm (positiveQuadraticMorseLevel t ht z).1) ∧
        ∃ D : M ≃ₘ^∞⟮Model (I → ℝ), Model (I → ℝ)⟯ M,
          (∀ x, f x = c - t ∧ morseSurgeryRadius t r₁ < ρ x ↔
            f (D x) = c + t ∧ morseSurgeryRadius t r₁ < ρ (D x)) ∧
          ∀ r ∈ Ioo r₁ r₂, ∀ (p : Sphere E) (q : Sphere V),
            D (T (p, r • (q : V))).1 = (H (r • (p : E), q)).1 := by
  let R₁ := morseSurgeryRadius t r₁
  let R₂ := morseSurgeryRadius t r₂
  have hR12 : R₁ < R₂ := morseSurgeryRadius_strictMonoOn t hr₁.le (hr₁.trans h12).le h12
  have hR2 : R₂ < Rmax :=
    (morseSurgeryRadius_strictMonoOn t (hr₁.trans h12).le (hr₁.trans (h12.trans h23)).le h23).trans_le hOuter
  let εInner := r₁ ^ 2 / 2
  let εOuter := (Rmax + R₂) / 2 - R₁
  have hSquare : 0 < r₁ ^ 2 := sq_pos_of_pos hr₁
  have hInner : 0 < εInner := half_pos hSquare
  have hOuterWidth : 0 < εOuter := by dsimp [εOuter]; linarith
  have hBand : R₂ < R₁ + εOuter := by dsimp [εOuter]; linarith
  have hRoom : R₁ + εOuter < Rmax := by dsimp [εOuter]; linarith
  let δ := min εInner (min ((c - t - l) / 2) ((u - (c + t)) / 2))
  have hδ : 0 < δ := lt_min hInner (lt_min (half_pos (sub_pos.mpr ha.1)) (half_pos (sub_pos.mpr hb.2)))
  have hδl : δ ≤ (c - t - l) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδu : δ ≤ (u - (c + t)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let l' := c - t - δ
  let u' := c + t + δ
  have hl' : l ≤ l' := by dsimp [l']; linarith [ha.1]
  have hu' : u' ≤ u := by dsimp [u']; linarith [hb.2]
  have ha' : c - t ∈ Ioo l' u' := ⟨by dsimp [l']; linarith, by dsimp [u']; linarith⟩
  have hb' : c + t ∈ Ioo l' u' := ⟨by dsimp [l']; linarith, by dsimp [u']; linarith⟩
  have hSafe' (h : ℝ) (hh : h ∈ Icc l' u') : |h - c| < R₁ - εInner := by
    have hLow := hh.1
    have hHigh := hh.2
    change c - t - δ ≤ h at hLow
    change h ≤ c + t + δ at hHigh
    have hδInner : δ ≤ εInner := min_le_left _ _
    have hAbs : |h - c| ≤ t + δ := abs_le.mpr ⟨by linarith, by linarith⟩
    unfold R₁ morseSurgeryRadius
    dsimp [εInner] at hδInner ⊢
    linarith
  have hContained : Icc l' u' ⊆ Icc l u := Icc_subset_Icc hl' hu'
  have hComp' : IsCompact (f ⁻¹' Icc l' u') :=
    hComp.of_isClosed_subset (isClosed_Icc.preimage hf.continuous) (preimage_mono hContained)
  exact exists_morseSurgeryTransition_asymmetric (m := m) (n := n) f hf A B e he hei hHeight ha' hb' ht hr₀
    hr₁ h12 h23 hInner hOuterWidth hBand hRoom hOuter hMax hChart hSafe' hComp'
    (fun x hx => hRegular x (hContained hx)) p₀ q₀

end

end Uniruledness.AbelianCover
