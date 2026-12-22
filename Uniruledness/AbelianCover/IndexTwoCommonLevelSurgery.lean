import Uniruledness.AbelianCover.DisjointMorseChartsSameIndex
import Uniruledness.AbelianCover.SimultaneousMorseSurgeryGluing
import Uniruledness.AbelianCover.UpperIndexOrderedMorseBandPSC
import Uniruledness.AbelianCover.OrientedRegularLevelAtlas

/-! A finite family of index-two critical points at one height in a
seven-manifold gives actual simultaneous framed circle surgery. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev R := J ℝ
private abbrev V := Euc 5
private abbrev Q := sphere (0 : V) 1
private abbrev L := J (Fin 6 → ℝ)

/-- Coordinates on a Morse surgery cap with the regular-level model. -/
def indexTwoSurgeryCapCoordinates : (ℂ × Euc 4) ≃L[ℝ] (Fin 6 → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    change finrank ℝ (ℂ × Euc 4) = finrank ℝ (Fin 6 → ℝ)
    rw [finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin])

variable {ι I M : Type} [Finite ι] [Nonempty ι] [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

local instance indexTwoCommonLevelCoreDimension : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩
local instance indexTwoCommonLevelNormalDimension : Fact (finrank ℝ V = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Regular levels enclosing the critical value have the explicit
simultaneous circle-surgery presentation, including the exact annuli. -/
def HasIndexTwoCommonLevelSurgery (f : M → ℝ) (p : ι → M) (c : ℝ) (maxHalfWidth : ℝ := 1) : Prop :=
    ∃ (t : ℝ) (ht : 0 < t) (_ : t < maxHalfWidth) (A : RegularLevelAtlas (I := I) f (c - t) 6)
      (B : RegularLevelAtlas (I := I) f (c + t) 6),
      letI := A.chartedSpace
      letI := A.isManifold
      letI := B.chartedSpace
      letI := B.isManifold
      (PositiveJacobianAtlas (J (I → ℝ)) M →
        PositiveJacobianAtlas L {x // f x = c - t} ∧ PositiveJacobianAtlas L {x // f x = c + t}) ∧
      ∃ (ρ : M → ℝ) (hρ : Continuous ρ) (r₁ r₂ r₃ : ℝ),
        0 < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧
        ∃ (T : ι → OpenPartialHomeomorph (Circle × V) {x // f x = c - t})
          (H : ι → OpenPartialHomeomorph (ℂ × Q) {x // f x = c + t})
          (e₀ : ι → OpenPartialHomeomorph M (ℂ × V)),
          Pairwise (fun i j => Disjoint (T i).target (T j).target) ∧
          Pairwise (fun i j => Disjoint (H i).target (H j).target) ∧
          {x : {x // f x = c - t} | ρ x.val ≤ morseSurgeryRadius t r₁} =
            ⋃ i, T i '' (univ ×ˢ closedBall (0 : V) r₁) ∧
          (∀ i, p i ∈ (e₀ i).source ∧ e₀ i (p i) = 0 ∧
            (∀ x ∈ (e₀ i).source, f x = c + quadraticMorseFunction (e₀ i x)) ∧
            (T i).source = univ ×ˢ ball (0 : V) r₃ ∧
            (H i).source = ball (0 : ℂ) r₂ ×ˢ univ ∧
            ContMDiffOn ((𝓡 1).prod (J V)) L ∞ (T i) (T i).source ∧
            ContMDiffOn L ((𝓡 1).prod (J V)) ∞ (T i).symm (T i).target ∧
            (∀ z ∈ (T i).source, (T i z).val = (e₀ i).symm (negativeQuadraticMorseLevel t ht z).val) ∧
            (∀ z ∈ (H i).source, (H i z).val = (e₀ i).symm (positiveQuadraticMorseLevel t ht z).val)) ∧
          let U : Opens {x // f x = c - t} :=
            ⟨{x | morseSurgeryRadius t r₁ < ρ x.val}, isOpen_lt continuous_const (hρ.comp continuous_subtype_val)⟩
          let K : Opens (ℂ × Q) := ⟨{z | ‖z.1‖ < r₂}, isOpen_lt continuous_fst.norm continuous_const⟩
          let N := Σ _ : ι, K
          letI : ChartedSpace (ℂ × Euc 4) (ℂ × Q) := productSelfChartedSpace
          letI : IsManifold (J (ℂ × Euc 4)) ω (ℂ × Q) := productSelf_isManifold
          letI : ChartedSpace (Fin 6 → ℝ) K := realLinearChartedSpace (M := K) indexTwoSurgeryCapCoordinates
          letI := realLinearChartedSpace_isManifold (M := K) (n := ∞) indexTwoSurgeryCapCoordinates
          letI : ChartedSpace (Fin 6 → ℝ) N := sigmaManifoldChartedSpace
          letI : IsManifold L ∞ N := sigmaManifold_isManifold
          ∃ e : OpenPartialHomeomorph U N,
            (∀ (x : U) (i : ι) (y : K), x ∈ e.source ∧ e x = ⟨i, y⟩ ↔
              ∃ r : ℝ, ∃ w : Circle, ∃ q : Q,
                r ∈ Ioo r₁ r₂ ∧ x.val = T i (w, r • (q : V)) ∧ y.val = (r • (w : ℂ), q)) ∧
            (∀ y : N, y ∈ e.target ↔ r₁ < ‖y.2.val.1‖) ∧
            ∃ (he : ContMDiffOn L L ∞ e e.source) (hei : ContMDiffOn L L ∞ e.symm e.target),
              letI := openOverlapChartedSpace (E := Fin 6 → ℝ) e
              letI := openOverlapGlue_isManifold e he hei
              ∃ G : OpenOverlapGlue e ≃ₘ^∞⟮L, L⟯ {x // f x = c + t},
                ∀ (i : ι) (y : K), G (openOverlapGlueInr e ⟨i, y⟩) = H i y.val

set_option maxHeartbeats 16800000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- The regular level just above a common index-two critical height
is simultaneous framed surgery on the level just below it. The
attaching tubes are the actual tubes in disjoint diagonal charts
around the given critical points. -/
theorem exists_framed_circle_surgeries_realizing_indexTwo_critical_level_within
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {x | mfderiv (J (I → ℝ)) R f x = 0}.Finite)
    (hDim : Fintype.card I = 7)
    (p : ι → M) (hp : Injective p) (c : ℝ)
    (hValue : ∀ i, f (p i) = c)
    (hCrit : ∀ i, mfderiv (J (I → ℝ)) R f (p i) = 0)
    (hMorse : ∀ i, IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f (p i)) 0).det)
    (hIndex : ∀ i, morseCriticalIndex (I := I) f (p i) = 2)
    {maxHalfWidth : ℝ} (hWidth : 0 < maxHalfWidth)
    (hAll : ∀ x, f x = c → mfderiv (J (I → ℝ)) R f x = 0 → x ∈ range p) :
    HasIndexTwoCommonLevelSurgery (I := I) f p c maxHalfWidth := by
  have hRankE : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hRankV : Module.finrank ℝ V = 5 := finrank_euclideanSpace_fin
  obtain ⟨e₀, hDisj, hLocal⟩ := exists_disjoint_diagonal_morse_charts_with_fixed_models ℂ V f hf p hp
    (by rw [hRankE, hRankV, hDim]) hCrit hMorse (fun i => (hIndex i).trans hRankE.symm)
  have hP (i : ι) := (hLocal i).1
  have hZ (i : ι) := (hLocal i).2.1
  have hE (i : ι) := (hLocal i).2.2.1
  have hEi (i : ι) := (hLocal i).2.2.2.1
  have hHeight (i : ι) (x : M) (hx : x ∈ (e₀ i).source) :
      f x = c + quadraticMorseFunction (e₀ i x) := by
    rw [(hLocal i).2.2.2.2 x hx, hValue i]
  have hOpen : IsOpen (⋂ i, (e₀ i).target) := isOpen_iInter_of_finite fun i => (e₀ i).open_target
  have hZero : (0 : ℂ × V) ∈ ⋂ i, (e₀ i).target :=
    mem_iInter.mpr fun i => hZ i ▸ (e₀ i).map_source (hP i)
  obtain ⟨r₀, hr₀, hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hZero)
  have hChart (i : ι) : ball (0 : ℂ × V) r₀ ⊆ (e₀ i).target := fun z hz => mem_iInter.mp (hBall hz) i
  obtain ⟨ε, hε, hIso⟩ := exists_larger_interval_with_same_finite_points (hFinite.image f) (le_rfl : c ≤ c)
  let r₁ := r₀ / 16
  let r₂ := r₀ / 8
  let r₃ := r₀ / 4
  let t := min (min (ε / 4) (r₁ ^ 2 / 2)) (maxHalfWidth / 2)
  have hr₁ : 0 < r₁ := by dsimp [r₁]; positivity
  have h12 : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have h23 : r₂ < r₃ := by dsimp [r₂, r₃]; linarith
  have ht : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (half_pos hWidth)
  have htMax : t < maxHalfWidth := (min_le_right _ _).trans_lt (half_lt_self hWidth)
  have ht₁ : t ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have ht₂ : t ≤ r₁ ^ 2 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hCritical (x : M) (hx : f x ∈ Icc (c - 2 * t) (c + 2 * t))
      (hX : mfderiv (J (I → ℝ)) R f x = 0) : f x = c ∧ x ∈ range p := by
    have hIn : f x ∈ Icc (c - ε) (c + ε) :=
      Icc_subset_Icc (by linarith) (by linarith) hx
    have he := hIso ⟨⟨x, hX, rfl⟩, hIn⟩
    have hEq : f x = c := he.2.antisymm he.1
    exact ⟨hEq, hAll x hEq hX⟩
  have hReg (x : M) (hx : f x ∈ Icc (c - 2 * t) (c + 2 * t))
      (hne : ∀ i, x ≠ (e₀ i).symm 0) : mfderiv (J (I → ℝ)) R f x ≠ 0 := by
    intro he
    obtain ⟨i, rfl⟩ := (hCritical x hx he).2
    exact hne i (((e₀ i).left_inv (hP i)).symm.trans (congrArg (e₀ i).symm (hZ i)))
  have hAtlas (a : ℝ) (hr : ∀ x, f x = a → mfderiv (J (I → ℝ)) R f x ≠ 0) :
      ∃ A : RegularLevelAtlas (I := I) f a 6,
        letI := A.chartedSpace
        PositiveJacobianAtlas (J (I → ℝ)) M → PositiveJacobianAtlas L {x // f x = a} := by
    by_cases hO : PositiveJacobianAtlas (J (I → ℝ)) M
    · obtain ⟨A, hPos⟩ := exists_oriented_regularLevelAtlas hO f (by decide : 0 < 6) hDim hf hr
      exact ⟨A, fun _ => hPos⟩
    · obtain ⟨A⟩ := exists_regularLevelAtlas f a 6 hDim hf hr
      exact ⟨A, fun h => (hO h).elim⟩
  obtain ⟨A, hAO⟩ := hAtlas (c - t) (fun x hx hxc =>
    (show c - t ≠ c by linarith) (hx.symm.trans (hCritical x (hx.symm ▸ ⟨by linarith, by linarith⟩) hxc).1))
  obtain ⟨B, hBO⟩ := hAtlas (c + t) (fun x hx hxc =>
    (show c + t ≠ c by linarith) (hx.symm.trans (hCritical x (hx.symm ▸ ⟨by linarith, by linarith⟩) hxc).1))
  let := A.chartedSpace
  let := A.isManifold
  let := B.chartedSpace
  let := B.isManifold
  let εI := r₁ ^ 2
  let εO := 2 * r₂ ^ 2
  let Rmax := r₀ ^ 2 / 2
  have hεI : 0 < εI := sq_pos_of_pos hr₁
  have hεO : 0 < εO := mul_pos (by norm_num) (sq_pos_of_pos (hr₁.trans h12))
  have hBand : morseSurgeryRadius t r₂ < morseSurgeryRadius t r₁ + εO := by
    dsimp [morseSurgeryRadius, εO]
    linarith
  have hR : morseSurgeryRadius t r₁ + εO < Rmax := by
    dsimp [morseSurgeryRadius, εO, Rmax, r₁, r₂]
    dsimp [r₁] at ht₂
    nlinarith [sq_pos_of_pos hr₀]
  have hOuter : morseSurgeryRadius t r₃ ≤ Rmax := by
    dsimp [morseSurgeryRadius, Rmax, r₃]
    dsimp [r₁] at ht₂
    nlinarith [sq_pos_of_pos hr₀]
  have hMax : Rmax < r₀ ^ 2 := by dsimp [Rmax]; nlinarith
  have hSafe (h : ℝ) (hh : h ∈ Icc (c - 2 * t) (c + 2 * t)) :
      |h - c| < morseSurgeryRadius t r₁ - εI := by
    have hBound : |h - c| ≤ 2 * t := abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
    dsimp [morseSurgeryRadius, εI]
    linarith
  let q₀ : Q := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  obtain ⟨ρ, hρ, T, H, hTD, hHD, hCover, hClosed, hPieces, D, hExt, hMatch⟩ :=
    exists_simultaneous_morseSurgeryTransition (m := 1) (n := 4) f hf A B e₀ hDisj hE hEi hHeight
      (show c - t ∈ Ioo (c - 2 * t) (c + 2 * t) from ⟨by linarith, by linarith⟩)
      (show c + t ∈ Ioo (c - 2 * t) (c + 2 * t) from ⟨by linarith, by linarith⟩)
      ht hr₀ hr₁ h12 h23 hεI hεO hBand hR hOuter hMax hChart hSafe (hCompact _ _) hReg
      (1 : Circle) q₀
  have allPieces (i : ι) := hPieces i
  choose hTS hTT hHS hHT hT hTi hH hHi hRadT hRadH hTE hHE using allPieces
  obtain ⟨e, hAnnulus, hTarget, he, hei, G, _, hGC⟩ :=
    exists_simultaneousFramedSurgery_realizes_morseTransition (n := 4) A B ρ hρ.continuous hr₁ h12 h23 D hExt
      indexTwoSurgeryCapCoordinates (1 : Circle) q₀ T H hTS hHS hHD hCover hRadT hRadH hMatch hH hHi
  exact ⟨t, ht, htMax, A, B, fun h => ⟨hAO h, hBO h⟩, ρ, hρ.continuous, r₁, r₂, r₃, hr₁, h12, h23, T, H, e₀, hTD, hHD, hClosed,
    fun i => ⟨hP i, hZ i, hHeight i, hTS i, hHS i, hT i, hTi i, hTE i, hHE i⟩,
    e, hAnnulus, hTarget, he, hei, G, hGC⟩

set_option maxHeartbeats 16800000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- The regular level just above a common index-two critical height
is simultaneous framed surgery on the level just below it. The
attaching tubes are the actual tubes in disjoint diagonal charts
around the given critical points. -/
theorem exists_framed_circle_surgeries_realizing_indexTwo_critical_level
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {x | mfderiv (J (I → ℝ)) R f x = 0}.Finite)
    (hDim : Fintype.card I = 7)
    (p : ι → M) (hp : Injective p) (c : ℝ)
    (hValue : ∀ i, f (p i) = c)
    (hCrit : ∀ i, mfderiv (J (I → ℝ)) R f (p i) = 0)
    (hMorse : ∀ i, IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f (p i)) 0).det)
    (hIndex : ∀ i, morseCriticalIndex (I := I) f (p i) = 2)
    (hAll : ∀ x, f x = c → mfderiv (J (I → ℝ)) R f x = 0 → x ∈ range p) :
    HasIndexTwoCommonLevelSurgery (I := I) f p c := by
  exact exists_framed_circle_surgeries_realizing_indexTwo_critical_level_within
    f hf hCompact hFinite hDim p hp c hValue hCrit hMorse hIndex zero_lt_one hAll

end

end Uniruledness.AbelianCover
