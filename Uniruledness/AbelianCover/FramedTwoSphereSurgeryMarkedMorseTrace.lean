import Uniruledness.AbelianCover.TwoSphereSurgeryMorseTrace
import Uniruledness.AbelianCover.TwoSphereSurgeryTraceLowerLevel
import Uniruledness.AbelianCover.TwoSphereSurgeryTraceUpperLevel
import Uniruledness.AbelianCover.TwoSphereSurgeryTraceSmoothMarkedLevels
import Uniruledness.AbelianCover.TwoSphereSurgeryTraceMorseChart
import Uniruledness.AbelianCover.OpenOverlapSigmaCompact

/-! A framed two-sphere surgery has a smooth quadratic trace with its
two prescribed levels marked by the original spaces. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ
private abbrev Core := sphere (0 : Euc 3) 1
private abbrev Belt := sphere (0 : Euc 4) 1
private abbrev OutsideModel := ℝ × Euc 6

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (Euc 6) M] [IsManifold (J (Euc 6)) ∞ M]

set_option maxHeartbeats 15500000 in
/-- Starting with a prescribed framed surgery, construct its
quadratic Morse trace. The two distinguished level homeomorphisms
are fixed by the given exterior and cap coordinates. They are
diffeomorphisms in the induced smooth level atlases. -/
theorem exists_framedTwoSphereSurgery_marked_morseTrace
    (T : OpenPartialHomeomorph (Core × Euc 4) M) {R₀ : ℝ}
    (hSrc : T.source = univ ×ˢ ball (0 : Euc 4) R₀)
    (hSmooth : ContMDiffOn ((𝓡 2).prod (J (Euc 4))) (J (Euc 6)) ∞ T T.source)
    (hInv : ContMDiffOn (J (Euc 6)) ((𝓡 2).prod (J (Euc 4))) ∞ T.symm T.target)
    (p₀ : Core) (q : Belt)
    {τ a b : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hab : a < b) (hb : b < R₀)
    (ρ : M → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (T (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = T '' (univ ×ˢ ball (0 : Euc 4) b))
    (e : OpenPartialHomeomorph (⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩ : Opens M)
      (twoSphereSurgeryCap b))
    (hES : e.source = {x | ρ x.val < b}) (hET : e.target = {y | a < ‖y.val.1‖})
    (hPolar : ∀ x ∈ e.source, ∃ r : ℝ, ∃ p : Core, ∃ q : Belt,
      r ∈ Ioo a b ∧ x.val = T (p, r • q.val) ∧ (e x).val = (r • p.val, q)) :
    letI := twoSphereSurgeryCapEuclideanChartedSpace b
    ∀ (_he : ContMDiffOn (J (Euc 6)) (J (Euc 6)) ∞ e e.source)
      (_hei : ContMDiffOn (J (Euc 6)) (J (Euc 6)) ∞ e.symm e.target),
      let l := -(τ + a ^ 2)
      let u := τ + a ^ 2
      let B := τ + 2 * b ^ 2
      let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
      let X := circleSurgeryTraceOutside U l u
      let Y := twoSphereSurgeryTraceHandle l u B
      letI : ChartedSpace (OutsideModel) (ℝ × U) := productSelfChartedSpace
      letI : IsManifold (J (OutsideModel)) ∞ (ℝ × U) := by
        rw [show J (OutsideModel) = (J ℝ).prod (J (Euc 6)) from modelWithCornersSelf_prod]
        exact IsManifold.prod ℝ U
      letI : ChartedSpace (OutsideModel) Y := realLinearChartedSpace (twoSphereSurgeryTraceHandleCoordinates)
      letI := realLinearChartedSpace_isManifold (M := Y) (n := ∞) (twoSphereSurgeryTraceHandleCoordinates)
      ∃ (G : OpenPartialHomeomorph X Y)
        (hG : ContMDiffOn (J (OutsideModel)) (J (OutsideModel)) ∞ G G.source)
        (hGi : ContMDiffOn (J (OutsideModel)) (J (OutsideModel)) ∞ G.symm G.target),
        letI := openOverlapChartedSpace (E := OutsideModel) G
        letI := openOverlapGlue_isManifold G hG hGi
        T2Space (OpenOverlapGlue G) ∧
        ∃ (y₀ : Y) (F : OpenOverlapGlue G → ℝ), y₀.val = 0 ∧
          ContMDiff (J (OutsideModel)) R ∞ F ∧
          (∀ x, F (openOverlapGlueInl G x) = x.val.1) ∧
          (∀ y, F (openOverlapGlueInr G y) = quadraticMorseFunction y.val) ∧
          {z | mfderiv (J (OutsideModel)) R F z = 0} = {openOverlapGlueInr G y₀} ∧
          (∀ lo hi : ℝ, l < lo → hi < u → IsCompact (F ⁻¹' Icc lo hi)) ∧
          ∃ (ht₀ : -τ ∈ Ioo l u) (ht₁ : τ ∈ Ioo l u)
            (D₀ : M ≃ₜ {z : OpenOverlapGlue G // F z = -τ})
            (D₁ : OpenOverlapGlue e ≃ₜ {z : OpenOverlapGlue G // F z = τ}),
            (∀ x : U, (D₀ x.val).val =
              openOverlapGlueInl G ((circleSurgeryTraceOutsideLevel l u (-τ) ht₀ x).val)) ∧
            (∀ z : twoSphereSurgeryTraceLowerDisk b, (D₀ (T z.val)).val =
              openOverlapGlueInr G ((twoSphereSurgeryTraceLowerHandleLevel hτ (ha.trans hab) ht₀ z).val)) ∧
            (∀ x, (D₁ (openOverlapGlueInl e x)).val =
              openOverlapGlueInl G ((circleSurgeryTraceOutsideLevel l u τ ht₁ x).val)) ∧
            (∀ y, (D₁ (openOverlapGlueInr e y)).val =
              openOverlapGlueInr G ((twoSphereSurgeryTraceUpperHandleLevel hτ (ha.trans hab) ht₁ y).val)) ∧
            let W := OpenOverlapGlue G
            letI := openOverlapChartedSpace (E := Euc 6) e
            letI := realLinearChartedSpace (M := W) (circleSurgeryTraceRealCoordinates 4)
            letI := realLinearChartedSpace_isManifold (M := W) (n := ∞) (circleSurgeryTraceRealCoordinates 4)
            SigmaCompactSpace W ∧
            ContMDiff (J (Fin 7 → ℝ)) R ∞ F ∧ F (openOverlapGlueInr G y₀) = 0 ∧
            {z | mfderiv (J (Fin 7 → ℝ)) R F z = 0} = {openOverlapGlueInr G y₀} ∧
            (∃ Q : OpenPartialHomeomorph W (Euc 3 × Euc 4),
              openOverlapGlueInr G y₀ ∈ Q.source ∧ Q (openOverlapGlueInr G y₀) = 0 ∧
              ContMDiffOn (J (Fin 7 → ℝ)) (J (Euc 3 × Euc 4)) ∞ Q Q.source ∧
              ContMDiffOn (J (Euc 3 × Euc 4)) (J (Fin 7 → ℝ)) ∞ Q.symm Q.target ∧
              ∀ z ∈ Q.source, F z = F (openOverlapGlueInr G y₀) + quadraticMorseFunction (Q z)) ∧
            HasPSCMorseChart (I := Fin 7) F (openOverlapGlueInr G y₀) 6 ∧
            ∃ (A₀ : RegularLevelAtlas (I := Fin 7) F (-τ) 6)
              (A₁ : RegularLevelAtlas (I := Fin 7) F τ 6),
              letI := A₀.chartedSpace
              letI := A₁.chartedSpace
              ∃ (E₀ : M ≃ₘ^∞⟮J (Euc 6), J (Fin 6 → ℝ)⟯ {z : W // F z = -τ})
                (E₁ : OpenOverlapGlue e ≃ₘ^∞⟮J (Euc 6), J (Fin 6 → ℝ)⟯ {z : W // F z = τ}),
                (∀ x, E₀ x = D₀ x) ∧ ∀ y, E₁ y = D₁ y := by
  let := twoSphereSurgeryCapEuclideanChartedSpace b
  intro he hei l u B U X Y
  let : ChartedSpace (OutsideModel) (ℝ × U) := productSelfChartedSpace
  let : IsManifold (J (OutsideModel)) ∞ (ℝ × U) := by
    rw [show J (OutsideModel) = (J ℝ).prod (J (Euc 6)) from modelWithCornersSelf_prod]
    exact IsManifold.prod ℝ U
  let : ChartedSpace (OutsideModel) Y := realLinearChartedSpace (twoSphereSurgeryTraceHandleCoordinates)
  let := realLinearChartedSpace_isManifold (M := Y) (n := ∞) (twoSphereSurgeryTraceHandleCoordinates)
  have ha₂ := sq_pos_of_pos ha
  have hl₀ : l < 0 := by dsimp [l]; linarith
  have hu₀ : 0 < u := by dsimp [u]; linarith
  have hl : -(τ + 2 * a ^ 2) ≤ l := by dsimp [l]; linarith
  have hu : u ≤ τ + 2 * a ^ 2 := by dsimp [u]; linarith
  have ht₀ : -τ ∈ Ioo l u := ⟨by dsimp [l]; linarith, by dsimp [u]; linarith⟩
  have ht₁ : τ ∈ Ioo l u := ⟨by dsimp [l]; linarith, by dsimp [u]; linarith⟩
  have hRadial (x : U) (hx : x ∈ e.source) : ρ x.val = ‖(e x).val.1‖ := by
    obtain ⟨r, p, v, hr, hX, hY⟩ := hPolar x hx
    have hr₀ := ha.trans hr.1
    have hN : ‖r • v.val‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀, mem_sphere_zero_iff_norm.mp v.property, mul_one]
    have hP : ‖r • p.val‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀, mem_sphere_zero_iff_norm.mp p.property, mul_one]
    rw [hX, hY, hRadius p _ (hN.trans_le hr.2.le), hN, hP]
  obtain ⟨G, hG, hGi, hHaus, hGS, _, hEnd, y₀, F, hy₀, hF, hLeft, hRight, hCrit, hComp⟩ :=
    exists_twoSphereSurgery_morseTrace_height p₀ q hτ hl₀ hu₀ ha hab hl hu ρ hρ e hES hET hRadial he hei
  let := openOverlapChartedSpace (E := OutsideModel) G
  let := openOverlapGlue_isManifold G hG hGi
  obtain ⟨D₀, hD₀L, hD₀R⟩ := exists_twoSphereSurgeryTrace_lowerLevel_homeomorph T hSrc p₀ q hτ ha hab hb
    ht₀ ρ hρ hRadius hBelow e hES hPolar G hGS (fun x hx => (hEnd x hx).2.2) F hLeft hRight
  obtain ⟨D₁, hD₁L, hD₁R⟩ := exists_twoSphereSurgeryTrace_upperLevel_homeomorph hτ ha hab ht₁
    (ρ ∘ Subtype.val) (fun x : U => x.property) e hES G hGS (fun x hx => (hEnd x hx).2.1)
    F hLeft hRight
  have hOnlyCrit (z : OpenOverlapGlue G) (hz : mfderiv (J (OutsideModel)) R F z = 0) :
      F z = 0 := by
    have hz' : z ∈ {z | mfderiv (J (OutsideModel)) R F z = 0} := hz
    rw [hCrit, mem_singleton_iff] at hz'
    rw [hz', hRight, hy₀]
    simp [quadraticMorseFunction]
  have hLevels := exists_twoSphereSurgeryTrace_smooth_marked_levels T hSrc hSmooth hInv hτ ha hab hb ht₀ ht₁ ρ hρ hBelow e
    he hei G hG hGi F hF hLeft hRight hOnlyCrit D₀ D₁ hD₀L hD₀R hD₁L hD₁R
  obtain ⟨_, hRightLocal⟩ := openOverlapGlue_isLocalDiffeomorph_inclusions G hG hGi
  let W := OpenOverlapGlue G
  let DW := diffeomorphToRealLinearChartedSpace (M := W) (n := ∞) (circleSurgeryTraceRealCoordinates 4)
  let DY := diffeomorphToRealLinearChartedSpace (M := Y) (n := ∞) (twoSphereSurgeryTraceHandleCoordinates)
  let := realLinearChartedSpace (M := W) (circleSurgeryTraceRealCoordinates 4)
  let := realLinearChartedSpace_isManifold (M := W) (n := ∞) (circleSurgeryTraceRealCoordinates 4)
  have hj : IsLocalDiffeomorph (J (Euc 3 × Euc 4)) (J (Fin 7 → ℝ)) ∞ (openOverlapGlueInr G) :=
    fun y => ((DY.isLocalDiffeomorph y).comp _ _ (hRightLocal y)).comp _ _
      (DW.isLocalDiffeomorph (openOverlapGlueInr G y))
  have hQuadratic := exists_twoSphereSurgeryTrace_center_MorseChart F (openOverlapGlueInr G) hj
    (openOverlapGlueInr_isOpenEmbedding G).injective hRight y₀ hy₀
  have hChart : HasPSCMorseChart (I := Fin 7) F (openOverlapGlueInr G y₀) 6 := by
    obtain ⟨Q, hQ, hQ₀, hQS, hQT, hQQ⟩ := hQuadratic
    exact ⟨3, 4, Q, by decide, by decide, by decide, hQ, hQ₀, hQS, hQT, hQQ⟩
  let : SigmaCompactSpace U := sigmaCompactSpace_manifold_open (H := Euc 6) U
  let : SigmaCompactSpace X := sigmaCompactSpace_manifold_open (H := OutsideModel) X
  let : SigmaCompactSpace Y := sigmaCompactSpace_manifold_open (H := Euc 3 × Euc 4) Y
  have hF' : ContMDiff (J (Fin 7 → ℝ)) R ∞ F := hF.comp DW.symm.contMDiff
  have hCrit' : {z | mfderiv (J (Fin 7 → ℝ)) R F z = 0} = {openOverlapGlueInr G y₀} := by
    rw [← hCrit]
    ext z
    exact (smoothHeight_critical_iff_in_localDiffeomorph_piece (fun _ => rfl)
      DW.symm.isLocalDiffeomorph hF z).symm
  have hZero := hOnlyCrit (openOverlapGlueInr G y₀) (by
    have h := mem_singleton (openOverlapGlueInr G y₀)
    rwa [← hCrit] at h)
  exact ⟨G, hG, hGi, hHaus, y₀, F, hy₀, hF, hLeft, hRight, hCrit, hComp,
    ht₀, ht₁, D₀, D₁, hD₀L, hD₀R, hD₁L, hD₁R, openOverlapGlue_sigmaCompact G, hF', hZero,
    hCrit', hQuadratic, hChart, hLevels⟩

end

end Uniruledness.AbelianCover
