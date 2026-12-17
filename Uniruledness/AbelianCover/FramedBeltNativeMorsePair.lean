import Uniruledness.AbelianCover.FramedMorseBeltForSpecifiedFlow
import Uniruledness.AbelianCover.FramedCircleSurgeryUniqueMorseConnection

/-! An index-two trace on the actual framed belt-crossing circle
gives an adjacent Morse pair with exactly one connecting orbit. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev S (n : ℕ) := J (Fin (n + 3) → ℝ)
private abbrev L (n : ℕ) := J (Fin (n + 2) → ℝ)
private abbrev H (n : ℕ) := J (Euc (n + 2))
private abbrev R := J ℝ

variable {M D E : Type} {n : ℕ}
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (Fin (n + 3) → ℝ) M] [IsManifold (S n) ∞ M]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 36500000 in
set_option synthInstance.maxHeartbeats 1200000 in
/-- Add an index-two trace on the framed circle crossing the original
index-one belt. In the resulting compact height band, the two critical
points have their exact Morse charts and a unique connecting orbit. -/
theorem exists_native_morse_pair_from_framed_belt
    (hn : 2 ≤ n) (hOrient : PositiveJacobianAtlas (S n) M)
    (f : M → ℝ) (hf : ContMDiff (S n) R ∞ f)
    (A : CompactGradientLikeFlow (D := Fin (n + 3) → ℝ) f)
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    (p : M) (hpCrit : mfderiv (S n) R f p = 0)
    {t₀ a u δ τ : ℝ} (hp : f p ∈ Ioo t₀ a) (hu : a < u)
    (hδ : 0 < δ) (hτ : 0 < τ) (hδL : t₀ ≤ f p - δ) (hδU : f p + δ ≤ u)
    (hOnly : ∀ x, f x ∈ Icc t₀ u → mfderiv (S n) R f x = 0 → x = p)
    (hPos : ∀ x, f x ∈ Ioc (f p) u → (0 : ℝ) < mfderiv (S n) R f x (A.field x))
    (hPath : ∀ s ∈ Ioo (f p - δ) (f p), PathConnectedSpace {x : M // f x = s})
    (c : OpenPartialHomeomorph M (D × E)) (hpC : p ∈ c.source) (h₀ : c p = 0)
    (hc : ContMDiffOn (S n) (J (D × E)) ∞ c c.source)
    (hci : ContMDiffOn (J (D × E)) (S n) ∞ c.symm c.target)
    (hQ : ∀ x ∈ c.source, f x = f p + quadraticMorseFunction (c x))
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) (hUS : U ⊆ c.source)
    (hModel : ∀ z : D × E, ∀ {b d : ℝ}, (0 : ℝ) ∈ Ioo b d →
      (∀ t ∈ Ioo b d, quadraticMorseGradientFlow t z ∈ c.target ∧
        c.symm (quadraticMorseGradientFlow t z) ∈ U) →
      ∀ t ∈ Ioo b d, A.flow (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z))
    (hD : finrank ℝ D = 1) (hE : finrank ℝ E = n + 2)
    (A₀ : RegularLevelAtlas (I := Fin (n + 3)) f t₀ (n + 2)) :
    letI := A₀.chartedSpace
    ∃ B : RegularLevelAtlas (I := Fin (n + 3)) f a (n + 2),
      letI := B.chartedSpace
      let Mₐ := {x // f x = a}
      letI := realLinearChartedSpace (M := Mₐ) (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
      ∃ (T : FramedInteriorCircleTube (H n) Mₐ (n + 1)) (r s : ℝ),
        0 < r ∧ r < s ∧ s < T.radius ∧
        ∃ (ρ : Mₐ → ℝ) (hρ : Continuous ρ),
          let U₀ : Opens Mₐ := ⟨{x | r < ρ x}, isOpen_lt continuous_const hρ⟩
          letI := circleSurgeryCapEuclideanChartedSpace n s
          ∃ (e : OpenPartialHomeomorph U₀ (circleSurgeryCap n s)),
            (∀ x y, x ∈ e.source ∧ e x = y ↔ FramedCircleAnnulusRel T r s x.val y.val) ∧
            letI := openOverlapChartedSpace (E := Euc (n + 2)) e
            ∃ (W : Type) (tW : TopologicalSpace W),
              letI := tW
              ∃ cW : ChartedSpace (Fin (n + 3) → ℝ) W,
                letI := cW
                ∃ mW : IsManifold (S n) ∞ W,
                  letI := mW
                  T2Space W ∧ SigmaCompactSpace W ∧
                  ∃ (F : W → ℝ) (p₁ p₂ : W)
                    (G : CompactGradientLikeFlow (D := Fin (n + 3) → ℝ) F),
                    ContMDiff (S n) R ∞ F ∧ F p₁ = f p ∧ F p₂ = a - (-τ) ∧
                    IsCompact (F ⁻¹' Icc t₀ (a - (-τ) + τ)) ∧
                    {z | F z ∈ Icc t₀ (a - (-τ) + τ) ∧ mfderiv (S n) R F z = 0} = {p₁, p₂} ∧
                    (∃ K : OpenPartialHomeomorph W (D × E),
                      p₁ ∈ K.source ∧ K p₁ = 0 ∧
                      ContMDiffOn (S n) (J (D × E)) ∞ K K.source ∧
                      ContMDiffOn (J (D × E)) (S n) ∞ K.symm K.target ∧
                      ∀ z ∈ K.source, F z = F p₁ + quadraticMorseFunction (K z)) ∧
                    (∃ K : OpenPartialHomeomorph W (Euc 2 × Euc (n + 1)),
                      p₂ ∈ K.source ∧ K p₂ = 0 ∧
                      ContMDiffOn (S n) (J (Euc 2 × Euc (n + 1))) ∞ K K.source ∧
                      ContMDiffOn (J (Euc 2 × Euc (n + 1))) (S n) ∞ K.symm K.target ∧
                      ∀ z ∈ K.source, F z = F p₂ + quadraticMorseFunction (K z)) ∧
                    (∃ z : W, F z = a ∧
                      Tendsto (fun t => G.flow (z, t)) atBot (𝓝 p₁) ∧
                      Tendsto (fun t => G.flow (z, t)) atTop (𝓝 p₂) ∧
                      ∀ y, Tendsto (fun t => G.flow (y, t)) atBot (𝓝 p₁) →
                        Tendsto (fun t => G.flow (y, t)) atTop (𝓝 p₂) → ∃ s : ℝ, G.flow (y, s) = z) ∧
                    ∃ (C₀ : RegularLevelAtlas (I := Fin (n + 3)) F t₀ (n + 2))
                      (C₁ : RegularLevelAtlas (I := Fin (n + 3)) F (a - (-τ) + τ) (n + 2)),
                      letI := C₀.chartedSpace
                      letI := C₁.chartedSpace
                      Nonempty ({x // f x = t₀} ≃ₘ^∞⟮L n, L n⟯ {z // F z = t₀}) ∧
                      Nonempty (OpenOverlapGlue e ≃ₘ^∞⟮H n, L n⟯ {z // F z = a - (-τ) + τ}) := by
  let := A₀.chartedSpace
  obtain ⟨_, belt, hBelt, B, _, T, hCross, _⟩ :=
    exists_framed_morse_belt_for_specified_flow hOrient f hf A hCompact p hp.2 hu hδ
      (fun x hx hDx => hOnly x ⟨hδL.trans hx.1, hx.2.trans hδU⟩ hDx)
      hPos hPath c hpC h₀ hc hci hQ hU hpU hUS hModel (by omega : 1 < n + 1)
      (by simp : Fintype.card (Fin (n + 3)) = (n + 1 + 1) + 1) hD hE
  let Mₐ := {x // f x = a}
  let := B.chartedSpace
  let := B.isManifold
  let Lₐ := (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
  let Dₐ := diffeomorphToRealLinearChartedSpace (M := Mₐ) (n := ∞) Lₐ
  let := realLinearChartedSpace (M := Mₐ) Lₐ
  let := realLinearChartedSpace_isManifold (M := Mₐ) (n := ∞) Lₐ
  have hCompₐ : IsCompact {x | f x = a} :=
    (hCompact a a).of_isClosed_subset (isClosed_singleton.preimage hf.continuous) fun _ hx => ⟨hx.ge, hx.le⟩
  let : CompactSpace Mₐ := isCompact_iff_compactSpace.mp hCompₐ
  let r := T.radius / 4
  let s := T.radius / 2
  have hr : 0 < r := by dsimp [r]; linarith [T.radius_pos]
  have hrs : r < s := by dsimp [r, s]; linarith [T.radius_pos]
  have hs : s < T.radius := by dsimp [s]; linarith [T.radius_pos]
  obtain ⟨ρ, hρ, hRadius, hBelow⟩ := exists_framedTube_radial_cutoff T.tube T.tube_source hs
  obtain ⟨e, hES, hET, hSwap, _, hPolar, he, hei, _, _, _⟩ :=
    exists_framedCircleSurgery_of_prescribed_cutoff T
      (⟨EuclideanSpace.single (0 : Fin (n + 1)) 1, by simp⟩)
      hr hrs hs ρ hρ hRadius (hBelow s le_rfl)
  let := circleSurgeryCapEuclideanChartedSpace n s
  let := openOverlapChartedSpace (E := Euc (n + 2)) e
  let q₀ : sphere (0 : Euc (n + 1)) 1 :=
    ⟨EuclideanSpace.single (0 : Fin (n + 1)) 1, by simp⟩
  have hGraph := framedCircleSurgery_overlap_iff_annulusRel T hr hs ρ hρ hRadius e hES hSwap hPolar
  have hTrace := exists_framedCircleSurgery_native_trace_flow hn T q₀ hτ hr hrs hs ρ hρ hRadius
    (hBelow s le_rfl) e hES hET hGraph he hei
  let η := min ((a - f p) / 2) ((u - a) / 2)
  have hη : 0 < η := lt_min (half_pos (sub_pos.mpr hp.2)) (half_pos (sub_pos.mpr hu))
  have hLower : f p < a - η := by dsimp [η]; linarith [min_le_left ((a - f p) / 2) ((u - a) / 2), hp.2]
  have hUpper : a + η < u := by dsimp [η]; linarith [min_le_right ((a - f p) / 2) ((u - a) / 2), hu]
  have hRf (x : M) (hx : f x ∈ Icc (a - η) (a + η)) : (0 : ℝ) < mfderiv (S n) R f x (A.field x) :=
    hPos x ⟨hLower.trans_le hx.1, hx.2.trans hUpper.le⟩
  have hR₀ (x : M) (hx : f x = t₀) : mfderiv (S n) R f x ≠ 0 := by
    intro h
    have h' := hOnly x (hx.symm ▸ ⟨le_rfl, hp.1.le.trans (hp.2.trans hu).le⟩) h
    rw [h'] at hx
    exact hp.1.ne hx.symm
  obtain ⟨z₀, hz₀⟩ := hCross
  have hSingle : ∃! z : Circle,
      Tendsto (fun t => A.flow ((Dₐ.symm (T.tube (z, 0))).val, t)) atBot (𝓝 p) := by
    have hZ (z : Circle) :
        Tendsto (fun t => A.flow ((Dₐ.symm (T.tube (z, 0))).val, t)) atBot (𝓝 p) ↔ z = z₀ :=
      (hBelt (T.tube (z, 0))).symm.trans (hz₀ z)
    exact ⟨z₀, (hZ z₀).mpr rfl, fun z h => (hZ z).mp h⟩
  obtain ⟨W, tW, cW, mW, hHaus, hSigma, F, P, q, G, hF, hpS, hpF, hqF, hP, hPi, hPS,
    hPf, hCrit, hC, _, hQ₂, hConn, C₀, C₁, hD₀, hD₁⟩ :=
    exists_framedCircleSurgery_unique_connection_of_native_trace f hf A hη hτ hr (hCompact t₀ (a + η))
      hRf hR₀ p hp A₀ B (T.tube (z₀, 0)) (fun z => T.tube (z, 0)) hTrace Dₐ hSingle
  let := tW
  let := cW
  let := mW
  let p₁ := P p
  have hCritBand : {z | F z ∈ Icc t₀ (a - -τ + τ) ∧ mfderiv (S n) R F z = 0} = {p₁, q} := by
    ext z
    constructor
    · rintro ⟨hz, hzC⟩
      have hz' : z ∈ {x | mfderiv (S n) R F x = 0} := hzC
      rw [hCrit] at hz'
      rcases hz' with ⟨x, ⟨hxS, hDx⟩, rfl⟩ | rfl
      · have hxF : f x ∈ Iio (a + η) := hPS hxS
        have hxp := hOnly x ⟨(hPf x hxS) ▸ hz.1, hxF.le.trans hUpper.le⟩ hDx
        exact Or.inl (congrArg P hxp)
      · exact Or.inr (mem_singleton _)
    · intro hz
      have hz' : z ∈ P '' {x | x ∈ P.source ∧ mfderiv (S n) R f x = 0} ∪ {q} := by
        rcases hz with rfl | rfl
        · exact Or.inl ⟨p, ⟨hpS, hpCrit⟩, rfl⟩
        · exact Or.inr (mem_singleton _)
      have hzCrit : z ∈ {y | mfderiv (S n) R F y = 0} := hCrit.symm ▸ hz'
      refine ⟨?_, hzCrit⟩
      rcases hz with rfl | rfl
      · rw [hpF]
        exact ⟨hp.1.le, by linarith [hp.2]⟩
      · rw [hqF]
        exact ⟨by linarith [hp.1, hp.2], le_add_of_nonneg_right hτ.le⟩
  let POpen : Opens M := ⟨P.source, P.open_source⟩
  have hPopen := isLocalDiffeomorph_openPartialHomeomorph_on_opens P hP hPi POpen (by rfl)
  obtain ⟨K, hpK, hK₀, hKs, hKi, hKQ⟩ :=
    exists_quadraticMorseChart_of_openPiece POpen ⟨p, hpS⟩ (fun x : POpen => P x.val)
      hPopen (fun x => (hPf x.val x.property).trans (zero_add _).symm) c hpC h₀ hc hci hQ
  exact ⟨B, T, r, s, hr, hrs, hs, ρ, hρ, e, hGraph, W, tW, cW, mW, hHaus, hSigma, F, p₁, q, G,
    hF, hpF, hqF, hC, hCritBand, ⟨K, hpK, hK₀, hKs, hKi, hKQ⟩, hQ₂, hConn, C₀, C₁, hD₀, hD₁⟩

end

end Uniruledness.AbelianCover
