import Uniruledness.AbelianCover.CircleSurgeryMorseTrace
import Uniruledness.AbelianCover.CircleSurgeryTraceLowerLevel
import Uniruledness.AbelianCover.CircleSurgeryTraceUpperLevel
import Uniruledness.AbelianCover.CircleSurgeryTraceSmoothMarkedLevels
import Uniruledness.AbelianCover.CircleSurgeryTraceMorseChart
import Uniruledness.AbelianCover.OpenOverlapSigmaCompact

/-! A framed circle surgery has a smooth quadratic trace with its
two prescribed levels marked by the original spaces. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ
private abbrev Sphere (n : ℕ) := sphere (0 : Euc (n + 1)) 1
private abbrev OutsideModel (n : ℕ) := ℝ × Euc (n + 2)

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [IsManifold (J (Euc (n + 2))) ∞ M]

set_option maxHeartbeats 15500000 in
/-- Starting with a prescribed framed surgery, construct its
quadratic Morse trace. The two distinguished level homeomorphisms
are fixed by the given exterior and cap coordinates. They are
diffeomorphisms in the induced smooth level atlases. -/
theorem exists_framedCircleSurgery_marked_morseTrace
    (T : FramedInteriorCircleTube (J (Euc (n + 2))) M (n + 1)) (q : Sphere n)
    {τ a b : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hab : a < b) (hb : b < T.radius)
    (ρ : M → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (T.tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = T.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (e : OpenPartialHomeomorph (⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩ : Opens M)
      (circleSurgeryCap n b))
    (hES : e.source = {x | ρ x.val < b}) (hET : e.target = {y | a < ‖y.val.1‖})
    (hGraph : ∀ x y, x ∈ e.source ∧ e x = y ↔ FramedCircleAnnulusRel T a b x.val y.val) :
    letI := circleSurgeryCapEuclideanChartedSpace n b
    ∀ (_he : ContMDiffOn (J (Euc (n + 2))) (J (Euc (n + 2))) ∞ e e.source)
      (_hei : ContMDiffOn (J (Euc (n + 2))) (J (Euc (n + 2))) ∞ e.symm e.target),
      let l := -(τ + a ^ 2)
      let u := τ + a ^ 2
      let B := τ + 2 * b ^ 2
      let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
      let X := circleSurgeryTraceOutside U l u
      let Y := circleSurgeryTraceHandle n l u B
      letI : ChartedSpace (OutsideModel n) (ℝ × U) := productSelfChartedSpace
      letI : IsManifold (J (OutsideModel n)) ∞ (ℝ × U) := by
        rw [show J (OutsideModel n) = (J ℝ).prod (J (Euc (n + 2))) from modelWithCornersSelf_prod]
        exact IsManifold.prod ℝ U
      letI : ChartedSpace (OutsideModel n) Y := realLinearChartedSpace (circleSurgeryTraceHandleCoordinates n)
      letI := realLinearChartedSpace_isManifold (M := Y) (n := ∞) (circleSurgeryTraceHandleCoordinates n)
      ∃ (G : OpenPartialHomeomorph X Y)
        (hG : ContMDiffOn (J (OutsideModel n)) (J (OutsideModel n)) ∞ G G.source)
        (hGi : ContMDiffOn (J (OutsideModel n)) (J (OutsideModel n)) ∞ G.symm G.target),
        letI := openOverlapChartedSpace (E := OutsideModel n) G
        letI := openOverlapGlue_isManifold G hG hGi
        T2Space (OpenOverlapGlue G) ∧
        ∃ (y₀ : Y) (F : OpenOverlapGlue G → ℝ), y₀.val = 0 ∧
          ContMDiff (J (OutsideModel n)) R ∞ F ∧
          (∀ x, F (openOverlapGlueInl G x) = x.val.1) ∧
          (∀ y, F (openOverlapGlueInr G y) = quadraticMorseFunction y.val) ∧
          {z | mfderiv (J (OutsideModel n)) R F z = 0} = {openOverlapGlueInr G y₀} ∧
          (∀ lo hi : ℝ, l < lo → hi < u → IsCompact (F ⁻¹' Icc lo hi)) ∧
          ∃ (ht₀ : -τ ∈ Ioo l u) (ht₁ : τ ∈ Ioo l u)
            (D₀ : M ≃ₜ {z : OpenOverlapGlue G // F z = -τ})
            (D₁ : OpenOverlapGlue e ≃ₜ {z : OpenOverlapGlue G // F z = τ}),
            (∀ x : U, (D₀ x.val).val =
              openOverlapGlueInl G ((circleSurgeryTraceOutsideLevel l u (-τ) ht₀ x).val)) ∧
            (∀ z : circleSurgeryTraceLowerDisk n b, (D₀ (T.tube z.val)).val =
              openOverlapGlueInr G ((circleSurgeryTraceLowerHandleLevel hτ (ha.trans hab) ht₀ z).val)) ∧
            (∀ x, (D₁ (openOverlapGlueInl e x)).val =
              openOverlapGlueInl G ((circleSurgeryTraceOutsideLevel l u τ ht₁ x).val)) ∧
            (∀ y, (D₁ (openOverlapGlueInr e y)).val =
              openOverlapGlueInr G ((circleSurgeryTraceUpperHandleLevel hτ (ha.trans hab) ht₁ y).val)) ∧
            let W := OpenOverlapGlue G
            letI := openOverlapChartedSpace (E := Euc (n + 2)) e
            letI := realLinearChartedSpace (M := W) (circleSurgeryTraceRealCoordinates n)
            letI := realLinearChartedSpace_isManifold (M := W) (n := ∞) (circleSurgeryTraceRealCoordinates n)
            SigmaCompactSpace W ∧
            ContMDiff (J (Fin (n + 3) → ℝ)) R ∞ F ∧ F (openOverlapGlueInr G y₀) = 0 ∧
            {z | mfderiv (J (Fin (n + 3) → ℝ)) R F z = 0} = {openOverlapGlueInr G y₀} ∧
            (∃ Q : OpenPartialHomeomorph W (Euc 2 × Euc (n + 1)),
              openOverlapGlueInr G y₀ ∈ Q.source ∧ Q (openOverlapGlueInr G y₀) = 0 ∧
              ContMDiffOn (J (Fin (n + 3) → ℝ)) (J (Euc 2 × Euc (n + 1))) ∞ Q Q.source ∧
              ContMDiffOn (J (Euc 2 × Euc (n + 1))) (J (Fin (n + 3) → ℝ)) ∞ Q.symm Q.target ∧
              ∀ z ∈ Q.source, F z = F (openOverlapGlueInr G y₀) + quadraticMorseFunction (Q z)) ∧
            (2 ≤ n → HasPSCMorseChart (I := Fin (n + 3)) F (openOverlapGlueInr G y₀) (n + 2)) ∧
            ∃ (A₀ : RegularLevelAtlas (I := Fin (n + 3)) F (-τ) (n + 2))
              (A₁ : RegularLevelAtlas (I := Fin (n + 3)) F τ (n + 2)),
              letI := A₀.chartedSpace
              letI := A₁.chartedSpace
              ∃ (E₀ : M ≃ₘ^∞⟮J (Euc (n + 2)), J (Fin (n + 2) → ℝ)⟯ {z : W // F z = -τ})
                (E₁ : OpenOverlapGlue e ≃ₘ^∞⟮J (Euc (n + 2)), J (Fin (n + 2) → ℝ)⟯ {z : W // F z = τ}),
                (∀ x, E₀ x = D₀ x) ∧ ∀ y, E₁ y = D₁ y := by
  let := circleSurgeryCapEuclideanChartedSpace n b
  intro he hei l u B U X Y
  let : ChartedSpace (OutsideModel n) (ℝ × U) := productSelfChartedSpace
  let : IsManifold (J (OutsideModel n)) ∞ (ℝ × U) := by
    rw [show J (OutsideModel n) = (J ℝ).prod (J (Euc (n + 2))) from modelWithCornersSelf_prod]
    exact IsManifold.prod ℝ U
  let : ChartedSpace (OutsideModel n) Y := realLinearChartedSpace (circleSurgeryTraceHandleCoordinates n)
  let := realLinearChartedSpace_isManifold (M := Y) (n := ∞) (circleSurgeryTraceHandleCoordinates n)
  have ha₂ := sq_pos_of_pos ha
  have hl₀ : l < 0 := by dsimp [l]; linarith
  have hu₀ : 0 < u := by dsimp [u]; linarith
  have hl : -(τ + 2 * a ^ 2) ≤ l := by dsimp [l]; linarith
  have hu : u ≤ τ + 2 * a ^ 2 := by dsimp [u]; linarith
  have ht₀ : -τ ∈ Ioo l u := ⟨by dsimp [l]; linarith, by dsimp [u]; linarith⟩
  have ht₁ : τ ∈ Ioo l u := ⟨by dsimp [l]; linarith, by dsimp [u]; linarith⟩
  have hRadial (x : U) (hx : x ∈ e.source) : ρ x.val = ‖(e x).val.1‖ := by
    obtain ⟨r, p, v, hr, hX, hY⟩ := (hGraph x (e x)).mp ⟨hx, rfl⟩
    have hr₀ := ha.trans hr.1
    have hN : ‖r • v.val‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀, mem_sphere_zero_iff_norm.mp v.property, mul_one]
    have hP : ‖r • p.val‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀, mem_sphere_zero_iff_norm.mp p.property, mul_one]
    rw [hX, hY, hRadius p _ (hN.trans_le hr.2.le), hN, hP]
  obtain ⟨G, hG, hGi, hHaus, hGS, _, hEnd, y₀, F, hy₀, hF, hLeft, hRight, hCrit, hComp⟩ :=
    exists_circleSurgery_morseTrace_height q hτ hl₀ hu₀ ha hab hl hu ρ hρ e hES hET hRadial he hei
  let := openOverlapChartedSpace (E := OutsideModel n) G
  let := openOverlapGlue_isManifold G hG hGi
  obtain ⟨D₀, hD₀L, hD₀R⟩ := exists_circleSurgeryTrace_lowerLevel_homeomorph T q hτ ha hab hb
    ht₀ ρ hρ hRadius hBelow e hES hGraph G hGS (fun x hx => (hEnd x hx).2.2) F hLeft hRight
  obtain ⟨D₁, hD₁L, hD₁R⟩ := exists_circleSurgeryTrace_upperLevel_homeomorph hτ ha hab ht₁
    (ρ ∘ Subtype.val) (fun x : U => x.property) e hES G hGS (fun x hx => (hEnd x hx).2.1)
    F hLeft hRight
  have hOnlyCrit (z : OpenOverlapGlue G) (hz : mfderiv (J (OutsideModel n)) R F z = 0) :
      F z = 0 := by
    have hz' : z ∈ {z | mfderiv (J (OutsideModel n)) R F z = 0} := hz
    rw [hCrit, mem_singleton_iff] at hz'
    rw [hz', hRight, hy₀]
    simp [quadraticMorseFunction]
  have hLevels := exists_circleSurgeryTrace_smooth_marked_levels T hτ ha hab hb ht₀ ht₁ ρ hρ hBelow e
    he hei G hG hGi F hF hLeft hRight hOnlyCrit D₀ D₁ hD₀L hD₀R hD₁L hD₁R
  obtain ⟨_, hRightLocal⟩ := openOverlapGlue_isLocalDiffeomorph_inclusions G hG hGi
  let W := OpenOverlapGlue G
  let DW := diffeomorphToRealLinearChartedSpace (M := W) (n := ∞) (circleSurgeryTraceRealCoordinates n)
  let DY := diffeomorphToRealLinearChartedSpace (M := Y) (n := ∞) (circleSurgeryTraceHandleCoordinates n)
  let := realLinearChartedSpace (M := W) (circleSurgeryTraceRealCoordinates n)
  let := realLinearChartedSpace_isManifold (M := W) (n := ∞) (circleSurgeryTraceRealCoordinates n)
  have hj : IsLocalDiffeomorph (J (ℂ × Euc (n + 1))) (J (Fin (n + 3) → ℝ)) ∞ (openOverlapGlueInr G) :=
    fun y => ((DY.isLocalDiffeomorph y).comp _ _ (hRightLocal y)).comp _ _
      (DW.isLocalDiffeomorph (openOverlapGlueInr G y))
  have hQuadratic := exists_circleSurgeryTrace_center_MorseChart F (openOverlapGlueInr G) hj
    (openOverlapGlueInr_isOpenEmbedding G).injective hRight y₀ hy₀
  have hChart (hn : 2 ≤ n) : HasPSCMorseChart (I := Fin (n + 3)) F (openOverlapGlueInr G y₀) (n + 2) := by
    obtain ⟨Q, hQ, hQ₀, hQS, hQT, hQQ⟩ := hQuadratic
    exact ⟨2, n + 1, Q, by decide, by omega, by omega, hQ, hQ₀, hQS, hQT, hQQ⟩
  let : SigmaCompactSpace U := sigmaCompactSpace_manifold_open (H := Euc (n + 2)) U
  let : SigmaCompactSpace X := sigmaCompactSpace_manifold_open (H := OutsideModel n) X
  let : SigmaCompactSpace Y := sigmaCompactSpace_manifold_open (H := ℂ × Euc (n + 1)) Y
  have hF' : ContMDiff (J (Fin (n + 3) → ℝ)) R ∞ F := hF.comp DW.symm.contMDiff
  have hCrit' : {z | mfderiv (J (Fin (n + 3) → ℝ)) R F z = 0} = {openOverlapGlueInr G y₀} := by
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
