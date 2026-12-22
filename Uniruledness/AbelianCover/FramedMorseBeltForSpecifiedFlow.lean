import Uniruledness.AbelianCover.FramedBeltOnOrientedRegularLevel
import Uniruledness.AbelianCover.MorseIndexOneBeltCrossingLoop
import Uniruledness.AbelianCover.MorseFlowLocalLevelSpheres
import Uniruledness.AbelianCover.TransportedMorseBeltBackwardSlice
import Uniruledness.AbelianCover.RegularBandAmbientFlowTransport
import Uniruledness.AbelianCover.TransverseAxisBeltCrossing

/-! Construct a framed crossing circle on an oriented regular level,
using the exact unstable sphere of the specified old flow. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ
private abbrev Sphere (E : Type) [NormedAddCommGroup E] := sphere (0 : E) 1

local instance specifiedFlowCircleDim : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

variable {I M D E : Type}
  [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 22000000 in
set_option synthInstance.maxHeartbeats 900000 in
/-- Transport the actual unstable sphere of an index-one point by the
specified old flow. The resulting framed crossing circle has exactly
one point with the old critical point as its backward limit. -/
theorem exists_framed_morse_belt_for_specified_flow
    (hOrient : PositiveJacobianAtlas (J (I → ℝ)) M)
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (A : CompactGradientLikeFlow (D := I → ℝ) f)
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    (p : M) {a u δ : ℝ} (ha : f p < a) (hu : a < u) (hδ : 0 < δ)
    (hOnly : ∀ x, f x ∈ Icc (f p - δ) (f p + δ) → mfderiv (J (I → ℝ)) R f x = 0 → x = p)
    (hPos : ∀ x, f x ∈ Ioc (f p) u → (0 : ℝ) < mfderiv (J (I → ℝ)) R f x (A.field x))
    (hPath : ∀ s ∈ Ioo (f p - δ) (f p),
      PathConnectedSpace {x : M // f x = s})
    (c : OpenPartialHomeomorph M (D × E)) (hp : p ∈ c.source) (h₀ : c p = 0)
    (hc : ContMDiffOn (J (I → ℝ)) (J (D × E)) ∞ c c.source)
    (hci : ContMDiffOn (J (D × E)) (J (I → ℝ)) ∞ c.symm c.target)
    (hQ : ∀ x ∈ c.source, f x = f p + quadraticMorseFunction (c x))
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) (hUS : U ⊆ c.source)
    (hModel : ∀ z : D × E, ∀ {b d : ℝ}, (0 : ℝ) ∈ Ioo b d →
      (∀ t ∈ Ioo b d, quadraticMorseGradientFlow t z ∈ c.target ∧
        c.symm (quadraticMorseGradientFlow t z) ∈ U) →
      ∀ t ∈ Ioo b d, A.flow (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z))
    {r : ℕ} (hr : 1 < r) (hDim : Fintype.card I = (r + 1) + 1)
    (hD : finrank ℝ D = 1) (hE : finrank ℝ E = r + 1) :
    ∃ (axis : ℝ → {x // f x = a}) (belt : Set {x // f x = a}),
      (∀ z : {x // f x = a}, z ∈ belt ↔ Tendsto (fun t => A.flow (z.val, t)) atBot (𝓝 p)) ∧
      ∃ B : RegularLevelAtlas (I := I) f a (r + 1),
        letI := B.chartedSpace
        letI := realLinearChartedSpace (M := {x // f x = a}) (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm
        PositiveJacobianAtlas (J (Euc (r + 1))) {x // f x = a} ∧
        ∃ T : FramedInteriorCircleTube (J (Euc (r + 1))) {x // f x = a} r,
          (∃ z : Circle, ∀ w : Circle, T.tube (w, 0) ∈ belt ↔ w = z) ∧
          (∃ (t₀ : ℝ) (θ : ℝ → ℝ), θ t₀ = 0 ∧ ContDiff ℝ ∞ θ ∧ 0 < deriv θ t₀ ∧
            (fun t => T.tube (Circle.exp (2 * Real.pi * t), 0)) =ᶠ[𝓝 t₀] axis ∘ θ) ∧
          letI : Fact (finrank ℝ E = r + 1) := ⟨hE⟩
          ∃ (e : Sphere E → {x // f x = a}) (z : Circle) (w : Sphere E),
            ContMDiff (𝓡 r) (J (Fin (r + 1) → ℝ)) ∞ e ∧ IsClosedEmbedding e ∧
            range e = belt ∧ T.tube (z, 0) = e w ∧
            IsTransverseIntersectionAt (D := Euc 1) (D' := Euc r) (F := Fin (r + 1) → ℝ)
              (fun x => T.tube (x, 0)) e z w := by
  obtain ⟨R₀, hR, hBall, hSpheres⟩ :=
    exists_morseFlow_local_level_spheres f c hp h₀ hQ A.flow hU hpU hUS hModel
  let η := min (δ / 2) ((a - f p) / 2)
  let s := min η (R₀ ^ 2 / 4)
  have hη : 0 < η := lt_min (half_pos hδ) (half_pos (sub_pos.mpr ha))
  have hs : 0 < s := lt_min hη (div_pos (sq_pos_of_pos hR) (by norm_num))
  have hsδ : s < δ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have hsA : f p + s < a := by
    have h := (min_le_left η (R₀ ^ 2 / 4)).trans (min_le_right (δ / 2) ((a - f p) / 2))
    linarith
  have hRoom : s ≤ R₀ ^ 2 / 4 := min_le_right _ _
  have hSR : Real.sqrt s < R₀ := (Real.sqrt_lt hs.le hR.le).mpr (by linarith [sq_pos_of_pos hR])
  have hRegL (x : M) (hx : f x = f p - s) : mfderiv (J (I → ℝ)) R f x ≠ 0 := by
    intro hx'
    have h := hOnly x ⟨by linarith, by linarith⟩ hx'
    rw [h] at hx
    linarith
  have hRegR (x : M) (hx : f x = f p + s) : mfderiv (J (I → ℝ)) R f x ≠ 0 := by
    intro hx'
    have h := hOnly x ⟨by linarith, by linarith⟩ hx'
    rw [h] at hx
    linarith
  have hPosA (x : M) (hx : f x = a) : (0 : ℝ) < mfderiv (J (I → ℝ)) R f x (A.field x) :=
    hPos x (hx.symm ▸ ⟨ha, hu.le⟩)
  have hRegA (x : M) (hx : f x = a) : mfderiv (J (I → ℝ)) R f x ≠ 0 :=
    fun h => ((hPosA x hx).ne') (by rw [h]; rfl)
  obtain ⟨BLower⟩ := exists_regularLevelAtlas f (f p - s) (r + 1) hDim hf hRegL
  obtain ⟨BUpper⟩ := exists_regularLevelAtlas f (f p + s) (r + 1) hDim hf hRegR
  obtain ⟨BMark⟩ := exists_regularLevelAtlas f a (r + 1) hDim hf hRegA
  let : PathConnectedSpace {x : M // f x = f p - s} := hPath _ ⟨by linarith, by linarith⟩
  let : Fact (finrank ℝ D = 0 + 1) := ⟨hD⟩
  let : Fact (finrank ℝ E = r + 1) := ⟨hE⟩
  let : Nontrivial D := Module.nontrivial_of_finrank_pos (by rw [hD]; decide)
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hE]; omega)
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (E := D) (x := 0) (r := 1)).mpr zero_le_one
  obtain ⟨w, hw⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
  have hOuter : morseSurgeryRadius s (R₀ / 4) ≤ R₀ ^ 2 / 2 := by
    unfold morseSurgeryRadius
    have h := min_le_right η (R₀ ^ 2 / 4)
    nlinarith
  have hC₀ : c.symm (0 : D × E) = p := h₀ ▸ c.left_inv hp
  obtain ⟨H, _, _, hHS, hH, ⟨hHs, hHi⟩, _, _, _, hSmooth⟩ :=
    exists_smooth_belt_crossing_circle_at_index_one_morse_transition (n := r) f hf BLower BUpper c hc hci hQ
      (l := f p - δ) (u := f p + δ) (r₀ := R₀) (r₁ := R₀ / 8) (r₂ := R₀ / 6) (r₃ := R₀ / 4)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hs hR
      (by linarith) (by linarith) (by linarith) hOuter (by linarith [sq_pos_of_pos hR])
      (fun z hz => (hBall z hz).1) (hCompact _ _)
      (fun x hx hne hCrit => hne ((hOnly x hx hCrit).trans hC₀.symm))
      ⟨v, hv⟩ ⟨w, hw⟩ (hE.symm ▸ (by omega : 1 < r + 1))
  obtain ⟨_, hSmooth⟩ := hSmooth (by omega)
  let : Nonempty {x // f x = f p + s} := ⟨H (0, ⟨w, hw⟩)⟩
  let l := f p + s / 2
  have hl : f p < l := by dsimp [l]; linarith
  have hPos' (x : M) (hx : f x ∈ Icc l u) : (0 : ℝ) < mfderiv (J (I → ℝ)) R f x (A.field x) :=
    hPos x ⟨hl.trans_le hx.1, hx.2⟩
  obtain ⟨Damb, hAmbient, hTracks⟩ := exists_compactRegularBand_ambientDiffeomorph_following_native_flow f hf A
    (l := l) (u := u) ⟨by dsimp [l]; linarith, hsA.trans hu⟩
    ⟨by dsimp [l]; linarith, hu⟩ (hCompact _ _) hPos' BUpper
  let := BUpper.chartedSpace
  let := BUpper.isManifold
  let := BMark.chartedSpace
  let := BMark.isManifold
  let Dlevel := BUpper.restrictDiffeomorph BMark Damb hAmbient
  let axis (t : ℝ) := Dlevel (H (t • v, ⟨w, hw⟩))
  let belt := range (fun z : Sphere E => Dlevel (H (0, z)))
  have hSmooth' : HasSmoothCircleCrossingBelt (F := Fin (r + 1) → ℝ) axis belt := by
    have h := hSmooth.map_diffeomorph Dlevel
    have hRange : Dlevel '' range (fun z : Sphere E => H (0, z)) = belt := by
      ext x
      constructor
      · rintro ⟨y, ⟨w, rfl⟩, rfl⟩
        exact ⟨w, rfl⟩
      · rintro ⟨w, rfl⟩
        exact ⟨H (0, w), mem_range_self w, rfl⟩
    change HasSmoothCircleCrossingBelt (F := Fin (r + 1) → ℝ) axis
      (Dlevel '' range (fun z : Sphere E => H (0, z))) at h
    rwa [hRange] at h
  let t := Real.sqrt s
  have ht : 0 < t := Real.sqrt_pos.mpr hs
  have htSq : t ^ 2 = s := Real.sq_sqrt hs.le
  let normalize (z : sphere (0 : E) t) : Sphere E :=
    ⟨t⁻¹ • z.val, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
        mem_sphere_zero_iff_norm.mp z.property, inv_mul_cancel₀ ht.ne'])⟩
  have hNormalize (z : sphere (0 : E) t) : t • (normalize z).val = z.val := by
    change t • (t⁻¹ • z.val) = z.val
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hSurj : Surjective normalize := by
    intro z
    have hZ : ‖t • z.val‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mem_sphere_zero_iff_norm.mp z.property, mul_one]
    let y : sphere (0 : E) t := ⟨t • z.val, mem_sphere_zero_iff_norm.mpr hZ⟩
    refine ⟨y, Subtype.ext ?_⟩
    change t⁻¹ • (t • z.val) = z.val
    rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  let e (z : sphere (0 : E) t) := Dlevel (H (0, normalize z))
  have hRange : range e = belt := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨normalize z, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨y, rfl⟩ := hSurj z
      exact ⟨y, rfl⟩
  have he (z : sphere (0 : E) t) : (H (0, normalize z)).val = c.symm (0, z.val) := by
    have hSrc : ((0 : D), normalize z) ∈ H.source :=
      hHS.symm ▸ ⟨mem_ball_self (by linarith), mem_univ _⟩
    rw [hH _ hSrc]
    congr 1
    change ((0 : D), Real.sqrt (s + ‖(0 : D)‖ ^ 2) • (normalize z).val) = _
    simp only [norm_zero, zero_pow (show (2 : ℕ) ≠ 0 by decide), add_zero]
    exact Prod.ext rfl (hNormalize z)
  have hOrb (z : sphere (0 : E) t) : ∃ s, (e z).val = A.flow (c.symm (0, z.val), s) := by
    change ∃ s, Damb (H (0, normalize z)).val = _
    rw [← he]
    exact hTracks _ (H (0, normalize z)).property
  obtain ⟨_, ePos, _, _, _, hSeed⟩ := hSpheres t ht hSR
  have hSeeds (z : sphere (0 : E) t) :
      Tendsto (fun s => A.flow (c.symm (0, z.val), s)) atBot (𝓝 p) :=
    (hSeed z).1 ▸ (hSeed z).2.2
  have hBelt (z : {x // f x = a}) : z ∈ belt ↔ Tendsto (fun t => A.flow (z.val, t)) atBot (𝓝 p) :=
    hRange ▸ mem_range_iff_backward_limit_of_transported_positive_sphere
      f hf A c ha h₀ hPosA hU hpU hUS hModel ht hSR hBall e hOrb hSeeds z
  have hC : IsCompact {x | f x = a} :=
    (hCompact a a).of_isClosed_subset (isClosed_singleton.preimage hf.continuous)
      (fun x hx => ⟨hx.ge, hx.le⟩)
  obtain ⟨B, hOrientB, T, hCross, t₀, θ, hθ₀, hθ, hSpeed, hGerm⟩ :=
    exists_framed_belt_on_oriented_regular_level hOrient f hr hDim hf hRegA hC BMark hSmooth'
  let := B.chartedSpace
  let := B.isManifold
  let := realLinearChartedSpace (M := {x // f x = a}) (EuclideanSpace.equiv (Fin (r + 1)) ℝ).symm
  let DB := BMark.diffeomorphOfSameLevel B (fun _ => Iff.rfl)
  let DH := @Diffeomorph.trans ℝ _ (Fin (r + 1) → ℝ) _ _ (Fin (r + 1) → ℝ) _ _
    (Fin (r + 1) → ℝ) _ _ (Fin (r + 1) → ℝ) _ (Fin (r + 1) → ℝ) _ (Fin (r + 1) → ℝ) _
    (J (Fin (r + 1) → ℝ)) (J (Fin (r + 1) → ℝ)) (J (Fin (r + 1) → ℝ))
    {x // f x = f p + s} _ BUpper.chartedSpace {x // f x = a} _ BMark.chartedSpace
    {x // f x = a} _ B.chartedSpace ∞ Dlevel DB
  let K := H.trans DH.toHomeomorph.toOpenPartialHomeomorph
  have hKS : K.source = H.source := by simp [K]
  have hKT : ∀ z ∈ K.target, DH.symm z ∈ H.target := fun _ hz => hz.2
  have hK : ContMDiffOn ((J D).prod (𝓡 r)) (J (Fin (r + 1) → ℝ)) ∞ K K.source := by
    rw [hKS]
    exact DH.contMDiff.comp_contMDiffOn hHs
  have hKi : ContMDiffOn (J (Fin (r + 1) → ℝ)) ((J D).prod (𝓡 r)) ∞ K.symm K.target :=
    hHi.comp DH.symm.contMDiff.contMDiffOn hKT
  have hK' (z : D × Sphere E) : K z = Dlevel (H z) := by
    change DB (Dlevel (H z)) = Dlevel (H z)
    exact Subtype.ext rfl
  have hZero (z : Sphere E) : ((0 : D), z) ∈ K.source := by
    rw [hKS, hHS]
    exact ⟨mem_ball_self (by linarith), mem_univ _⟩
  have hKrange : range (fun z : Sphere E => K (0, z)) = belt := by simp only [hK', belt]
  have hKe : ContMDiff (𝓡 r) (J (Fin (r + 1) → ℝ)) ∞ (fun z : Sphere E => K (0, z)) :=
    hK.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) hZero
  have hKemb : IsClosedEmbedding (fun z : Sphere E => K (0, z)) :=
    Continuous.isClosedEmbedding hKe.continuous (fun x y he => congrArg Prod.snd (K.injOn (hZero x) (hZero y) he))
  have hv₀ : v ≠ 0 := by
    intro h
    simp [h] at hv
  have hGerm' : (fun t => T.tube (Circle.exp (2 * Real.pi * t), 0)) =ᶠ[𝓝 t₀]
      (fun t => K (θ t • v, ⟨w, hw⟩)) := by
    filter_upwards [hGerm] with t ht
    rw [hK']
    exact ht
  let L : (D × Euc r) ≃L[ℝ] (Fin (r + 1) → ℝ) :=
    (LinearEquiv.ofFinrankEq (R := ℝ) (D × Euc r) (Fin (r + 1) → ℝ)
      (by rw [Module.finrank_prod, hD, finrank_euclideanSpace_fin, Module.finrank_fin_fun]; omega)).toContinuousLinearEquiv
  have hTrans := transverse_axis_belt_crossing K hK hKi L hD v hv₀ ⟨w, hw⟩ (hZero _)
    (fun x => T.tube (x, 0)) t₀ θ hθ₀ hθ hSpeed hGerm'
  have hMeet : T.tube (Circle.exp (2 * Real.pi * t₀), 0) = K (0, ⟨w, hw⟩) := by
    simpa only [hθ₀, zero_smul] using hGerm'.eq_of_nhds
  exact ⟨axis, belt, hBelt, B, hOrientB, T, hCross, ⟨t₀, θ, hθ₀, hθ, hSpeed, hGerm⟩,
    ⟨fun z => K (0, z), _, _, hKe, hKemb, hKrange, hMeet, hTrans⟩⟩

end

end Uniruledness.AbelianCover
