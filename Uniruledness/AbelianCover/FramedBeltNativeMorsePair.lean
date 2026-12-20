import Uniruledness.AbelianCover.FramedMorseBeltForSpecifiedFlow
import Uniruledness.AbelianCover.FramedCircleSurgeryUniqueMorseConnection
import Uniruledness.AbelianCover.MorseConnectingOrbitTubeAtLevel
import Uniruledness.AbelianCover.PartialDiffeomorphismOfRegularLevels
import Uniruledness.AbelianCover.ProperMorseExtendedConnectingTubes
import Uniruledness.AbelianCover.WideTerminalDiskForUniqueMorseConnection
import Uniruledness.AbelianCover.TransportedMorseDisksOfUniqueConnection
import Uniruledness.AbelianCover.WideMorseTubeFromTransportedDisks
import Uniruledness.AbelianCover.CubicWidthMorseCancellation
import Uniruledness.AbelianCover.CenteredTransverseMorseTube
import Uniruledness.AbelianCover.RelativeMorsePairCancellation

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
private abbrev V (n : ℕ) := Euc (n + 1) × Euc 1

local instance beltPairCircleDim : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

variable {M D E : Type} {n : ℕ}
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (Fin (n + 3) → ℝ) M] [IsManifold (S n) ∞ M]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The crossing condition only concerns the parametrized core
and the actual unstable belt sphere. No normal framing of the
attaching circle enters this condition. -/
def HasSpecifiedMorseBeltCrossingData
    (f : M → ℝ) (A : CompactGradientLikeFlow (D := Fin (n + 3) → ℝ) f)
    (p : M) (a : ℝ) (B : RegularLevelAtlas (I := Fin (n + 3)) f a (n + 2))
    (hE : finrank ℝ E = n + 2) (g : C(Circle, {x // f x = a})) : Prop :=
  letI := B.chartedSpace
  letI := realLinearChartedSpace (M := {x // f x = a}) (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
  ∃ belt : Set {x // f x = a},
    (∀ z : {x // f x = a}, z ∈ belt ↔ Tendsto (fun t => A.flow (z.val, t)) atBot (𝓝 p)) ∧
    PositiveJacobianAtlas (H n) {x // f x = a} ∧
    (∃ z : Circle, ∀ w : Circle, g w ∈ belt ↔ w = z) ∧
    letI : Fact (finrank ℝ E = (n + 1) + 1) := ⟨hE⟩
    ∃ (e : sphere (0 : E) 1 → {x // f x = a}) (z : Circle) (w : sphere (0 : E) 1),
      ContMDiff (𝓡 (n + 1)) (L n) ∞ e ∧ IsClosedEmbedding e ∧
      range e = belt ∧ g z = e w ∧
      IsTransverseIntersectionAt (D := Euc 1) (D' := Euc (n + 1)) (F := Fin (n + 2) → ℝ) g e z w

set_option maxHeartbeats 55000000 in
set_option synthInstance.maxHeartbeats 1200000 in
/-- The native index-one/index-two pair cancellation works for any
framing of the specified transverse belt-crossing core. -/
theorem exists_native_morse_pair_of_specified_framed_belt
    (hn : 2 ≤ n)
    (f : M → ℝ) (hf : ContMDiff (S n) R ∞ f)
    (A : CompactGradientLikeFlow (D := Fin (n + 3) → ℝ) f)
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    (p : M) (hpCrit : mfderiv (S n) R f p = 0)
    {t₀ a u δ τ : ℝ} (hp : f p ∈ Ioo t₀ a) (hu : a < u)
    (hδ : 0 < δ) (hτ : 0 < τ) (hδL : t₀ ≤ f p - δ) (hδU : f p + δ ≤ u)
    (hOnly : ∀ x, f x ∈ Icc t₀ u → mfderiv (S n) R f x = 0 → x = p)
    (hPos : ∀ x, f x ∈ Ioc (f p) u → (0 : ℝ) < mfderiv (S n) R f x (A.field x))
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
    (A₀ : RegularLevelAtlas (I := Fin (n + 3)) f t₀ (n + 2))
    (B : RegularLevelAtlas (I := Fin (n + 3)) f a (n + 2))
    (T : letI := B.chartedSpace
      letI := realLinearChartedSpace (M := {x // f x = a}) (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
      FramedInteriorCircleTube (H n) {x // f x = a} (n + 1))
    (hData : letI := B.chartedSpace
      letI := realLinearChartedSpace (M := {x // f x = a}) (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
      HasSpecifiedMorseBeltCrossingData f A p a B hE T.core)
    {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (hs : letI := B.chartedSpace
      letI := realLinearChartedSpace (M := {x // f x = a}) (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
      s < T.radius)
    (ρ : {x // f x = a} → ℝ) (hρ : Continuous ρ)
    (hRadius : letI := B.chartedSpace
      letI := realLinearChartedSpace (M := {x // f x = a}) (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
      ∀ z v, ‖v‖ ≤ s → ρ (T.tube (z, v)) = ‖v‖)
    (hBelow : letI := B.chartedSpace
      letI := realLinearChartedSpace (M := {x // f x = a}) (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
      ρ ⁻¹' Iio s = T.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) s)) :
    letI := A₀.chartedSpace
    letI := B.chartedSpace
    let Mₐ := {x // f x = a}
    letI := realLinearChartedSpace (M := Mₐ) (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
    let U₀ : Opens Mₐ := ⟨{x | r < ρ x}, isOpen_lt continuous_const hρ⟩
    letI := circleSurgeryCapEuclideanChartedSpace n s
    ∃ (e : OpenPartialHomeomorph U₀ (circleSurgeryCap n s)),
      e.source = {x | ρ x.val < s} ∧ e.target = {y | r < ‖y.val.1‖} ∧
      ContMDiffOn (H n) (H n) ∞ e e.source ∧ ContMDiffOn (H n) (H n) ∞ e.symm e.target ∧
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
                (∀ y, Tendsto (fun t => G.flow (y, t)) atBot (𝓝 p₁) →
                  Tendsto (fun t => G.flow (y, t)) atTop (𝓝 p₂) → ∃ s : ℝ, G.flow (y, s) = z) ∧
                ((∀ x, f x ∈ Icc t₀ a → x ≠ p → (0 : ℝ) < mfderiv (S n) R f x (A.field x)) →
                  HasExtendedSeparableMorseOrbitTube (I := Fin (n + 3)) D E F G.flow z p₁ p₂ ∧
                  (∃ K : OpenPartialHomeomorph W (ℂ × Euc (n + 1)),
                    HasTransportedOrthogonalNegativeMorseDisk F G.field G.flow z p₁ p₂ t₀ K) ∧
                  (∃ w : ℂ, ‖w‖ = 1 ∧ ∀ k ∈ Ioo t₀ (F p₁),
                    HasWideTerminalMorseTube (D := Fin (n + 3) → ℝ) F G.flow z p₁ p₂ k w (Euc (n + 1))) ∧
                  ∃ (Kp : OpenPartialHomeomorph W (D × E)) (Kq : OpenPartialHomeomorph W (ℂ × Euc (n + 1))),
                    ∀ a b, a ∈ Ioo (F p₁) (F p₂) → b ∈ Ioo (F p₁) (F p₂) →
                      HasTransportedMorseDisksOfUniqueConnection (D := Fin (n + 3) → ℝ)
                        F G.flow z p₁ p₂ a b Kp Kq)) ∧
              (∃ (l u : ℝ) (b : Euc (n + 1)) (c : Euc 1) (U : Set (V n))
                  (K : OpenPartialHomeomorph (V n × ℝ) W) (σ : V n × ℝ → ℝ),
                a ∈ Ioo l u ∧ IsOpen U ∧ (b, c) ∈ U ∧ K.source = U ×ˢ Ioo l u ∧
                ContMDiffOn ((J (V n)).prod R) (S n) ∞ K K.source ∧
                ContMDiffOn (S n) ((J (V n)).prod R) ∞ K.symm K.target ∧
                (∀ z ∈ K.source, F (K z) = z.2 ∧
                  (Tendsto (fun t => G.flow (K z, t)) atBot (𝓝 p₁) ↔ z.1.2 = c) ∧
                  (Tendsto (fun t => G.flow (K z, t)) atTop (𝓝 p₂) ↔ z.1.1 = b)) ∧
                ∀ z ∈ U, ∀ s t, s ∈ Ioo l u → t ∈ Ioo l u →
                  G.flow (K (z, s), σ (z, t) - σ (z, s)) = K (z, t)) ∧
              ∃ (C₀ : RegularLevelAtlas (I := Fin (n + 3)) F t₀ (n + 2))
                (C₁ : RegularLevelAtlas (I := Fin (n + 3)) F (a - (-τ) + τ) (n + 2)),
                letI := C₀.chartedSpace
                letI := C₁.chartedSpace
                Nonempty ({x // f x = t₀} ≃ₘ^∞⟮L n, L n⟯ {z // F z = t₀}) ∧
                Nonempty (OpenOverlapGlue e ≃ₘ^∞⟮H n, L n⟯ {z // F z = a - (-τ) + τ}) ∧
                ((∀ x, f x ∈ Icc t₀ a → x ≠ p → (0 : ℝ) < mfderiv (S n) R f x (A.field x)) →
                  Nonempty ({x // f x = t₀} ≃ₘ^∞⟮L n, H n⟯ OpenOverlapGlue e)) := by
  let := A₀.chartedSpace
  let := B.chartedSpace
  let := realLinearChartedSpace (M := {x // f x = a}) (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
  let : Fact (finrank ℝ E = (n + 1) + 1) := ⟨hE⟩
  obtain ⟨belt, hBelt, hOrientB, hCrossCore, eBelt, zB, wB, heBelt, hEB, hRangeBelt, hMeetCore, hTransCore⟩ := hData
  have hCross : ∃ z : Circle, ∀ w : Circle, T.tube (w, 0) ∈ belt ↔ w = z := by
    simpa only [T.tube_core] using hCrossCore
  have hMeetB : T.tube (zB, 0) = eBelt wB := by
    simpa only [T.tube_core] using hMeetCore
  have hTransB : IsTransverseIntersectionAt (D := Euc 1) (D' := Euc (n + 1)) (F := Fin (n + 2) → ℝ)
      (fun x => T.tube (x, 0)) eBelt zB wB := by
    rw [funext T.tube_core]
    exact hTransCore
  let : Fact (finrank ℝ E = (n + 1) + 1) := ⟨hE⟩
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
  obtain ⟨e, hES, hET, hSwap, _, hPolar, he, hei, _, _, _⟩ :=
    exists_framedCircleSurgery_of_prescribed_cutoff T
      (⟨EuclideanSpace.single (0 : Fin (n + 1)) 1, by simp⟩)
      hr hrs hs ρ hρ hRadius hBelow
  let := circleSurgeryCapEuclideanChartedSpace n s
  let := openOverlapChartedSpace (E := Euc (n + 2)) e
  let q₀ : sphere (0 : Euc (n + 1)) 1 :=
    ⟨EuclideanSpace.single (0 : Fin (n + 1)) 1, by simp⟩
  have hGraph := framedCircleSurgery_overlap_iff_annulusRel T hr hs ρ hρ hRadius e hES hSwap hPolar
  have hTrace := exists_framedCircleSurgery_native_trace_flow hn T q₀ hτ hr hrs hs ρ hρ hRadius
    hBelow e hES hET hGraph he hei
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
    hPf, hCrit, hC, _, hQ₂, ⟨z, hz, hzP, hzQ, hUnique⟩, ⟨b, hpB, hLeft⟩,
    ⟨Kq, hKq, hKqi, hKq₀, hKqF, Uq, hUq, hqUq, hUqK, hQMatch⟩, hWide,
    ⟨lₘ, uₘ, haₘ, hKₘ, hSlₘ⟩,
    ⟨Bₘ, Dₘ, _, hBackₘ, hForwardₘ⟩, C₀, C₁, hD₀, hD₁⟩ :=
    exists_framedCircleSurgery_unique_connection_of_native_trace f hf A hη hτ hr (hCompact t₀ (a + η))
      hRf hR₀ p hp A₀ B (T.tube (z₀, 0)) (fun z => T.tube (z, 0)) hTrace Dₐ hSingle
  let := tW
  let := cW
  let := mW
  let p₁ := P p
  let : T2Space W := hHaus
  let : SigmaCompactSpace W := hSigma
  let := Bₘ.chartedSpace
  let j (z : Circle) := T.tube (z, 0)
  have hJSource (z : Circle) : (z, (0 : Euc (n + 1))) ∈ T.tube.source := by
    rw [T.tube_source]
    exact ⟨mem_univ _, mem_ball_self T.radius_pos⟩
  have hJs₀ : ContMDiff (𝓡 1) (H n) ∞ j :=
    T.smooth.comp_contMDiff (contMDiff_id.prodMk contMDiff_const) hJSource
  have hJs : ContMDiff (𝓡 1) (L n) ∞ j :=
    (contMDiff_id_from_realLinearChartedSpace (M := Mₐ) Lₐ).comp hJs₀
  have hJEmb : IsClosedEmbedding j := Continuous.isClosedEmbedding hJs.continuous
    (fun x y he => congrArg Prod.fst (T.tube.injOn (hJSource x) (hJSource y) he))
  have hRangeDm {X : Type} (g : X → Mₐ) (x : Mₐ) :
      Dₘ x ∈ range (Dₘ ∘ g) ↔ x ∈ range g := by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, Dₘ.injective hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, congrArg Dₘ hy⟩
  have hBackward : range (Dₘ ∘ eBelt) =
      {x | Tendsto (fun t => G.flow (x.val, t)) atBot (𝓝 p₁)} := by
    ext y
    obtain ⟨x, rfl⟩ := Dₘ.surjective y
    have hNative : x ∈ range eBelt ↔ Tendsto (fun t => A.flow (x.val, t)) atBot (𝓝 p) := by
      rw [hRangeBelt]
      exact hBelt x
    exact (hRangeDm eBelt x).trans (hNative.trans (hBackₘ x).symm)
  have hForward : range (Dₘ ∘ j) =
      {x | Tendsto (fun t => G.flow (x.val, t)) atTop (𝓝 q)} := by
    ext y
    obtain ⟨x, rfl⟩ := Dₘ.surjective y
    exact (hRangeDm j x).trans (hForwardₘ x).symm
  have hTrans := (hTransB.symm hJs heBelt).comp_diffeomorph Dₘ
  obtain ⟨b₁, b₂, V₀, K₀, σ, hV₀, hbV, hK₀S, hK₀s, hK₀i, _, hK₀L, hK₀Track⟩ :=
    exists_morse_connecting_orbit_tube_at_level F hF G.field G.smooth_field G.flow G.smooth_flow
      G.flow_zero G.integral_curve G.flow_add G.nonnegative_height hKₘ hSlₘ haₘ Bₘ
      (by simp) p₁ q (Dₘ ∘ eBelt) (Dₘ ∘ j)
      (Dₘ.contMDiff.comp heBelt) (Dₘ.contMDiff.comp hJs)
      (Dₘ.toHomeomorph.isClosedEmbedding.comp hEB) (Dₘ.toHomeomorph.isClosedEmbedding.comp hJEmb)
      hBackward hForward wB zB (congrArg Dₘ hMeetB.symm) hTrans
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
  have hExtended (hA : ∀ x, f x ∈ Icc t₀ a → x ≠ p →
      (0 : ℝ) < mfderiv (S n) R f x (A.field x)) :
      HasExtendedSeparableMorseOrbitTube (I := Fin (n + 3)) D E F G.flow z p₁ q ∧
      (∃ K : OpenPartialHomeomorph W (ℂ × Euc (n + 1)),
        HasTransportedOrthogonalNegativeMorseDisk F G.field G.flow z p₁ q t₀ K) ∧
      (∃ w : ℂ, ‖w‖ = 1 ∧ ∀ k ∈ Ioo t₀ (F p₁),
        HasWideTerminalMorseTube (D := Fin (n + 3) → ℝ) F G.flow z p₁ q k w (Euc (n + 1))) ∧
      ∃ (Kp : OpenPartialHomeomorph W (D × E)) (Kq : OpenPartialHomeomorph W (ℂ × Euc (n + 1))),
        ∀ a b, a ∈ Ioo (F p₁) (F q) → b ∈ Ioo (F p₁) (F q) →
          HasTransportedMorseDisksOfUniqueConnection (D := Fin (n + 3) → ℝ)
            F G.flow z p₁ q a b Kp Kq := by
    let U₁ := U ∩ (P.source ∩ f ⁻¹' Iio b)
    have hU₁ : IsOpen U₁ := hU.inter (P.open_source.inter (isOpen_Iio.preimage hf.continuous))
    have hpU₁ : p ∈ U₁ := ⟨hpU, hpS, hpB⟩
    have hU₁P : U₁ ⊆ P.source := inter_subset_right.trans inter_subset_left
    have hU₁c : U₁ ⊆ c.source := inter_subset_left.trans hUS
    have hAMatch := field_eq_morseChartGradient_of_local_flow f A c hci hU hUS hModel
    have hMatch (x : M) (hx : x ∈ U₁) : G.field (P x) =
        openChartPushforwardField P (morseChartGradientField (F := Fin (n + 3) → ℝ) c) (P x) := by
      rw [hLeft x hx.2.1 hx.2.2, openChartPushforwardField_apply_source P A.field hx.2.1,
        openChartPushforwardField_apply_source P (morseChartGradientField (F := Fin (n + 3) → ℝ) c) hx.2.1, hAMatch x hx.1]
    let Kp := P.symm.trans c
    obtain ⟨hKp, hKpi, hKp₀, hKpF, hUp, hpUp, hUpK, hPMatch⟩ :=
      transported_quadraticMorseChart_matching_field f F P c hP hPi hc hci h₀
        (fun x hx => (hPf x hx).trans (zero_add _).symm) hQ G.field hU₁ hpU₁ hU₁P hU₁c hMatch
    have hpA : F p₁ < a := hpF.symm ▸ hp.2
    have haQ : a < F q := by rw [hqF]; linarith
    have hKpq : IsCompact (F ⁻¹' Icc (F p₁) (F q)) :=
      hC.of_isClosed_subset (isClosed_Icc.preimage hF.continuous)
        (preimage_mono (Icc_subset_Icc (hpF.symm ▸ hp.1.le) (hqF.symm ▸ le_add_of_nonneg_right hτ.le)))
    have hT₀ : t₀ < F p₁ := hpF.symm ▸ hp.1
    obtain ⟨ξ, hξ, hWpos⟩ := hWide hA
    let η := min ξ (F p₁ - t₀)
    have hη : 0 < η := lt_min hξ (sub_pos.mpr hT₀)
    have hWpos' (x : W) (hx : F x ∈ Icc (F p₁ - η) (F q + η)) :
        x ≠ p₁ → x ≠ q → (0 : ℝ) < mfderiv (S n) R F x (G.field x) := by
      apply hWpos x
      exact ⟨by linarith [hx.1, min_le_right ξ (F p₁ - t₀)],
        hx.2.trans (add_le_add_right (min_le_left ξ (F p₁ - t₀)) _)⟩
    have hPos' (x : W) (hx : F x ∈ Ioo (F p₁) (F q)) :
        (0 : ℝ) < mfderiv (S n) R F x (G.field x) :=
      hWpos x ⟨hT₀.le.trans hx.1.le, hx.2.le.trans (le_add_of_nonneg_right hξ.le)⟩
        (fun he => hx.1.ne (congrArg F he).symm) (fun he => hx.2.ne (congrArg F he))
    have hUnique' (y : W) (hy : F y = a)
        (hP : Tendsto (fun t => G.flow (y, t)) atBot (𝓝 p₁))
        (hQ : Tendsto (fun t => G.flow (y, t)) atTop (𝓝 q)) : y = z := by
      obtain ⟨t, ht⟩ := hUnique y hP hQ
      have htZero := eq_orbit_times_of_same_regular_height F hF G.field G.flow G.integral_curve
        G.nonnegative_height (fun w hw => hPos' w (hw.symm ▸ ⟨hpA, haQ⟩)) y ((congrArg F ht).trans hz)
        ((congrArg F (G.flow_zero y)).trans hy)
      exact (G.flow_zero y).symm.trans (htZero ▸ ht)
    have hDim' : finrank ℝ D + finrank ℝ E = n + 2 + 1 := by omega
    have hIndex : finrank ℝ ℂ = finrank ℝ D + 1 := by rw [Complex.finrank_real_complex, hD]
    have hCoindex : finrank ℝ E = finrank ℝ (Euc (n + 1)) + 1 := by simp [hE]
    obtain ⟨v, hv, l, u', r', O, _, K, hl, hu', hr', hO, hOU, hKS, hKs, hKi, hpK, hqK, _, hOrbit,
      hProfile, hL, hU, hDL, hDU, hKC, ⟨y₀, y₁, hEscape, hLeftArc, hRightArc⟩,
      ⟨w, L, hw, hLaxis, hLquad, hPGerm⟩⟩ :=
      exists_extended_separable_tube_of_unique_morse_connection F hF G.field G.smooth_field
        G.flow G.smooth_flow G.flow_zero G.integral_curve G.flow_add G.nonnegative_height
        hKpq hpA haQ ⟨z, hz⟩ hPos' hzP hzQ hUnique' ⟨η, hη, hWpos'⟩ Bₘ (by omega) hDim' hIndex hCoindex
        Kp Kq hKp hKpi hKq hKqi hKp₀ hKq₀ hKpF hKqF hUp hUq hpUp hqUq hUpK hUqK hPMatch hQMatch
    have hFixed (t : ℝ) : G.flow (p₁, t) = p₁ := by
      have hZ := (hPMatch p₁ hpUp).trans (morseChartGradientField_eq_zero_at_center Kp hKp₀)
      have he : (fun t => G.flow (p₁, t)) = fun _ : ℝ => p₁ :=
        isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (G.smooth_field.of_le (by simp))
          (G.integral_curve p₁) (isMIntegralCurve_const hZ) (G.flow_zero p₁)
      exact congrFun he t
    have hKqBand : IsCompact (F ⁻¹' Icc t₀ (F q)) :=
      hC.of_isClosed_subset (isClosed_Icc.preimage hF.continuous)
        (preimage_mono (Icc_subset_Icc le_rfl (hqF.symm ▸ le_add_of_nonneg_right hτ.le)))
    have hDisk := exists_transported_orthogonal_negative_disk_of_unique_morse_connection F hF G.field
      G.smooth_field G.flow G.smooth_flow G.flow_zero G.integral_curve G.flow_add G.nonnegative_height
      hKqBand hT₀ (hz.symm ▸ ⟨hpA, haQ⟩) hFixed
      (fun x hx => hWpos x ⟨hx.1, hx.2.trans (le_add_of_nonneg_right hξ.le)⟩)
      hzP hzQ hUnique Kq hKq hKqi hKq₀ hKqF hUq hqUq hUqK hQMatch
    have hFullDisks (a b : ℝ) (ha : a ∈ Ioo (F p₁) (F q)) (hb : b ∈ Ioo (F p₁) (F q)) :
        HasTransportedMorseDisksOfUniqueConnection (D := Fin (n + 3) → ℝ) F G.flow z p₁ q a b Kp Kq :=
      exists_transported_morse_disks_of_unique_connection F hF G.field G.smooth_field G.flow G.smooth_flow
        G.flow_zero G.integral_curve G.flow_add G.nonnegative_height hKpq hPos' (hz.symm ▸ ⟨hpA, haQ⟩)
        hzP hzQ hUnique ha hb Kp Kq hKp hKpi hKq hKqi hKp₀ hKq₀ hKpF hKqF hUp hUq
        hpUp hqUq hUpK hUqK hPMatch hQMatch
    refine ⟨⟨v, hv, l, u', r', O, K, hl, hu', hr', hO, hOU, hKS, hKs, hKi, hpK, hqK, hOrbit,
      hProfile, hL, hU, hDL, hDU, hKC⟩, ⟨Kq, hDisk⟩, ⟨w, hw, ?_⟩, Kp, Kq, hFullDisks⟩
    intro k hk
    have hAxis : Icc l u' ×ˢ ({0} : Set (D × OrthogonalTo v)) ⊆ K.source :=
      hKS.symm ▸ prod_mono hOU (singleton_subset_iff.mpr (mem_ball_self hr'))
    obtain ⟨S, hSs, hSi, hSH, hSAxis, hSCrit, ε, hε, δ, hδ, hThin, hTerminal⟩ :=
      exists_wide_terminal_disk_chart_of_unique_morse_connection F hF G.field G.flow
        G.flow_zero G.integral_curve G.flow_add G.nonnegative_height (hpA.trans haQ) hFixed hPos' hzP
        Kq hKqF hDisk hl hu' K hAxis hKs hKi hpK hqK hOrbit y₀ y₁ hEscape hLeftArc hRightArc w hw L
        hLaxis hLquad hPGerm hk hProfile
    have hSub : Icc (0 : ℝ) 1 ⊆ Icc l u' := Icc_subset_Icc hl.le hu'.le
    exact ⟨l, u', S, hl, hu', hSs, hSi, hSH, (hSAxis 0 (hSub ⟨le_rfl, zero_le_one⟩)).2.trans hpK,
      (hSAxis 1 (hSub ⟨zero_le_one, le_rfl⟩)).2.trans hqK,
      fun t ht => (hOrbit t ht).imp fun _ h => (hSAxis t (hSub (Ioo_subset_Icc_self ht))).2.trans h,
      hL, hU, hDL, hDU, hSCrit, ε, hε, δ, hδ, hThin, hTerminal⟩
  have hCancellation (hA : ∀ x, f x ∈ Icc t₀ a → x ≠ p →
      (0 : ℝ) < mfderiv (S n) R f x (A.field x)) :
      Nonempty ({x // f x = t₀} ≃ₘ^∞⟮L n, H n⟯ OpenOverlapGlue e) := by
    let := C₀.chartedSpace
    let := C₁.chartedSpace
    have hpA : F p₁ < a := hpF.symm ▸ hp.2
    have haQ : a < F q := by rw [hqF]; linarith
    have hT₀ : t₀ < F p₁ := hpF.symm ▸ hp.1
    have hUpperQ : F q < a - (-τ) + τ := by rw [hqF]; linarith
    obtain ⟨ξ, hξ, hWpos⟩ := hWide hA
    have hPos' (y : W) (hy : F y ∈ Ioo (F p₁) (F q)) : (0 : ℝ) < mfderiv (S n) R F y (G.field y) :=
      hWpos y ⟨hT₀.le.trans hy.1.le, hy.2.le.trans (le_add_of_nonneg_right hξ.le)⟩
        (fun he => hy.1.ne (congrArg F he).symm) (fun he => hy.2.ne (congrArg F he))
    have hUnique' (y : W) (hy : F y = a)
        (hP : Tendsto (fun t => G.flow (y, t)) atBot (𝓝 p₁))
        (hQ : Tendsto (fun t => G.flow (y, t)) atTop (𝓝 q)) : y = z := by
      obtain ⟨t, ht⟩ := hUnique y hP hQ
      have htZero := eq_orbit_times_of_same_regular_height F hF G.field G.flow G.integral_curve
        G.nonnegative_height (fun w hw => hPos' w (hw.symm ▸ ⟨hpA, haQ⟩)) y ((congrArg F ht).trans hz)
        ((congrArg F (G.flow_zero y)).trans hy)
      exact (G.flow_zero y).symm.trans (htZero ▸ ht)
    obtain ⟨_, _, _, Kp, Kq', hDisks⟩ := hExtended hA
    let lo := (F p₁ + a) / 2
    let hi := (a + F q) / 2
    have hlo : lo ∈ Ioo (F p₁) a := by dsimp [lo]; constructor <;> linarith
    have hhi : hi ∈ Ioo a (F q) := by dsimp [hi]; constructor <;> linarith
    have hDiskData := hDisks lo hi ⟨hlo.1, hlo.2.trans haQ⟩ ⟨hpA.trans hhi.1, hhi.2⟩
    let : Nontrivial D := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ D)
    let L₁ : D ≃ₗᵢ[ℝ] Euc 1 :=
      (stdOrthonormalBasis ℝ D).equiv (stdOrthonormalBasis ℝ (Euc 1)) (finCongr (by simpa using hD))
    have hCenterK : ((b₁, b₂), a) ∈ K₀.source := hK₀S.symm ▸ ⟨hbV, haₘ⟩
    obtain ⟨hCenterF, hCenterP, hCenterQ⟩ := hK₀L _ hCenterK
    have hCenterEq : K₀ ((b₁, b₂), a) = z := hUnique' _ hCenterF (hCenterP.mpr rfl) (hCenterQ.mpr rfl)
    obtain ⟨C, hCs, hCi, hCAt, hCEq, hCT, hCL⟩ :=
      exists_centered_transverse_morse_tube F
        (fun y => Tendsto (fun t => G.flow (y, t)) atBot (𝓝 p₁))
        (fun y => Tendsto (fun t => G.flow (y, t)) atTop (𝓝 q)) K₀ hK₀s hK₀i b₁ b₂
        ⟨hpA, haQ⟩ hCenterK hK₀L L₁.toContinuousLinearEquiv
    have hCAt' : (F z, (0 : D × Euc (n + 1))) ∈ C.source := hz.symm ▸ hCAt
    have hCEq' : C (F z, 0) = z := by rw [hz, hCEq, hCenterEq]
    have hpOut : p₁ ∉ C.target := fun he => (hCT he).1.false
    have hqOut : q ∉ C.target := fun he => (hCT he).2.false
    have hIndex : finrank ℝ ℂ = finrank ℝ D + 1 := by rw [Complex.finrank_real_complex, hD]
    have hCoindex : finrank ℝ E = finrank ℝ (Euc (n + 1)) + 1 := by simp [hE]
    obtain ⟨l, hl, u', hu', hlH, huH, SWidth, hSs, hSi, hSH, hSp, hSq, hWidths⟩ :=
      exists_wide_morse_tube_of_transported_disks F hF G.field G.flow G.flow_zero
        G.integral_curve G.flow_add G.nonnegative_height (hz.symm ▸ ⟨hpA, haQ⟩)
        hPos' hUnique hlo.1 (hz.symm ▸ hlo.2) (hz.symm ▸ hhi.1) hhi.2 Kp Kq'
        hDiskData hIndex hCoindex C hCs hCi hCAt' hCEq' (fun y hy => (hCL y hy).1)
        (fun y hy => (hCL y hy).2.1) (fun y hy => (hCL y hy).2.2) hpOut hqOut
    obtain ⟨g, hg, ⟨J₀, _, _, hEq, hFJ, hGJ⟩, hRemoved⟩ :=
      exists_cancel_morse_pair_of_cubic_width_chart F hF p₁ q hT₀ (hz.symm ▸ hpA) (hz.symm ▸ haQ)
        hUpperQ SWidth hSs hSi hl hu' hSp hSq
        (fun y hy hd => hCritBand ▸ (show y ∈ {x | F x ∈ Icc t₀ (a - -τ + τ) ∧ mfderiv (S n) R F x = 0}
          from ⟨Ioo_subset_Icc_self hy, hd⟩)) hlH huH hSH hWidths
    obtain ⟨d⟩ := exists_originalLevelDiffeomorph_of_supported_morse_pair_removal hg
      (hT₀.trans (hpA.trans (haQ.trans hUpperQ))) (by simp : Fintype.card (Fin (n + 3)) = (n + 2) + 1)
      C₀ C₁ hC hCritBand hEq hFJ hGJ hRemoved
    obtain ⟨d₀⟩ := hD₀
    obtain ⟨d₁⟩ := hD₁
    exact ⟨(d₀.trans d).trans d₁.symm⟩
  exact ⟨e, hES, hET, he, hei, hGraph,
    W, tW, cW, mW, hHaus, hSigma, F, p₁, q, G,
    hF, hpF, hqF, hC, hCritBand, ⟨K, hpK, hK₀, hKs, hKi, hKQ⟩, hQ₂, ⟨z, hz, hzP, hzQ, hUnique, hExtended⟩,
    ⟨lₘ, uₘ, b₁, b₂, V₀, K₀, σ, haₘ, hV₀, hbV, hK₀S, hK₀s, hK₀i, hK₀L, hK₀Track⟩,
    C₀, C₁, hD₀, hD₁, hCancellation⟩

set_option maxHeartbeats 55000000 in
set_option synthInstance.maxHeartbeats 1200000 in
/-- Add an index-two trace on the framed circle crossing the original
index-one belt. In the resulting compact height band, the two critical
points have exact Morse charts and a unique connecting orbit with
a regular tube exhibiting its transverse limiting slices. -/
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
          PositiveJacobianAtlas (H n) Mₐ ∧
          (∀ z v, ‖v‖ ≤ s → ρ (T.tube (z, v)) = ‖v‖) ∧
          ρ ⁻¹' Iio s = T.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) s) ∧
          ∃ (e : OpenPartialHomeomorph U₀ (circleSurgeryCap n s)),
            e.source = {x | ρ x.val < s} ∧ e.target = {y | r < ‖y.val.1‖} ∧
            ContMDiffOn (H n) (H n) ∞ e e.source ∧ ContMDiffOn (H n) (H n) ∞ e.symm e.target ∧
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
                      (∀ y, Tendsto (fun t => G.flow (y, t)) atBot (𝓝 p₁) →
                        Tendsto (fun t => G.flow (y, t)) atTop (𝓝 p₂) → ∃ s : ℝ, G.flow (y, s) = z) ∧
                      ((∀ x, f x ∈ Icc t₀ a → x ≠ p → (0 : ℝ) < mfderiv (S n) R f x (A.field x)) →
                        HasExtendedSeparableMorseOrbitTube (I := Fin (n + 3)) D E F G.flow z p₁ p₂ ∧
                        (∃ K : OpenPartialHomeomorph W (ℂ × Euc (n + 1)),
                          HasTransportedOrthogonalNegativeMorseDisk F G.field G.flow z p₁ p₂ t₀ K) ∧
                        (∃ w : ℂ, ‖w‖ = 1 ∧ ∀ k ∈ Ioo t₀ (F p₁),
                          HasWideTerminalMorseTube (D := Fin (n + 3) → ℝ) F G.flow z p₁ p₂ k w (Euc (n + 1))) ∧
                        ∃ (Kp : OpenPartialHomeomorph W (D × E)) (Kq : OpenPartialHomeomorph W (ℂ × Euc (n + 1))),
                          ∀ a b, a ∈ Ioo (F p₁) (F p₂) → b ∈ Ioo (F p₁) (F p₂) →
                            HasTransportedMorseDisksOfUniqueConnection (D := Fin (n + 3) → ℝ)
                              F G.flow z p₁ p₂ a b Kp Kq)) ∧
                    (∃ (l u : ℝ) (b : Euc (n + 1)) (c : Euc 1) (U : Set (V n))
                        (K : OpenPartialHomeomorph (V n × ℝ) W) (σ : V n × ℝ → ℝ),
                      a ∈ Ioo l u ∧ IsOpen U ∧ (b, c) ∈ U ∧ K.source = U ×ˢ Ioo l u ∧
                      ContMDiffOn ((J (V n)).prod R) (S n) ∞ K K.source ∧
                      ContMDiffOn (S n) ((J (V n)).prod R) ∞ K.symm K.target ∧
                      (∀ z ∈ K.source, F (K z) = z.2 ∧
                        (Tendsto (fun t => G.flow (K z, t)) atBot (𝓝 p₁) ↔ z.1.2 = c) ∧
                        (Tendsto (fun t => G.flow (K z, t)) atTop (𝓝 p₂) ↔ z.1.1 = b)) ∧
                      ∀ z ∈ U, ∀ s t, s ∈ Ioo l u → t ∈ Ioo l u →
                        G.flow (K (z, s), σ (z, t) - σ (z, s)) = K (z, t)) ∧
                    ∃ (C₀ : RegularLevelAtlas (I := Fin (n + 3)) F t₀ (n + 2))
                      (C₁ : RegularLevelAtlas (I := Fin (n + 3)) F (a - (-τ) + τ) (n + 2)),
                      letI := C₀.chartedSpace
                      letI := C₁.chartedSpace
                      Nonempty ({x // f x = t₀} ≃ₘ^∞⟮L n, L n⟯ {z // F z = t₀}) ∧
                      Nonempty (OpenOverlapGlue e ≃ₘ^∞⟮H n, L n⟯ {z // F z = a - (-τ) + τ}) ∧
                      ((∀ x, f x ∈ Icc t₀ a → x ≠ p → (0 : ℝ) < mfderiv (S n) R f x (A.field x)) →
                        Nonempty ({x // f x = t₀} ≃ₘ^∞⟮L n, H n⟯ OpenOverlapGlue e)) := by
  let := A₀.chartedSpace
  obtain ⟨_, belt, hBelt, B, hOrientB, T, hCross, _, ⟨eBelt, zB, wB, heBelt, hEB, hRangeBelt, hMeetB, hTransB⟩⟩ :=
    exists_framed_morse_belt_for_specified_flow hOrient f hf A hCompact p hp.2 hu hδ
      (fun x hx hDx => hOnly x ⟨hδL.trans hx.1, hx.2.trans hδU⟩ hDx)
      hPos hPath c hpC h₀ hc hci hQ hU hpU hUS hModel (by omega : 1 < n + 1)
      (by simp : Fintype.card (Fin (n + 3)) = (n + 1 + 1) + 1) hD hE
  let := B.chartedSpace
  let := realLinearChartedSpace (M := {x // f x = a}) (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
  have hData : HasSpecifiedMorseBeltCrossingData f A p a B hE T.core := by
    refine ⟨belt, hBelt, hOrientB, ?_, eBelt, zB, wB, heBelt, hEB, hRangeBelt, ?_, ?_⟩
    · simpa only [T.tube_core] using hCross
    · simpa only [T.tube_core] using hMeetB
    · simpa only [T.tube_core] using hTransB
  let r := T.radius / 4
  let s := T.radius / 2
  have hr : 0 < r := by dsimp [r]; linarith [T.radius_pos]
  have hrs : r < s := by dsimp [r, s]; linarith [T.radius_pos]
  have hs : s < T.radius := by dsimp [s]; linarith [T.radius_pos]
  obtain ⟨ρ, hρ, hRadius, hBelow⟩ := exists_framedTube_radial_cutoff T.tube T.tube_source hs
  exact ⟨B, T, r, s, hr, hrs, hs, ρ, hρ, hOrientB, hRadius, hBelow s le_rfl,
    exists_native_morse_pair_of_specified_framed_belt hn f hf A hCompact p hpCrit hp hu
      hδ hτ hδL hδU hOnly hPos c hpC h₀ hc hci hQ hU hpU hUS hModel hD hE A₀ B T hData
      hr hrs hs ρ hρ hRadius (hBelow s le_rfl)⟩

end

end Uniruledness.AbelianCover
