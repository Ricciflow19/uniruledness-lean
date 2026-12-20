import Uniruledness.AbelianCover.TwoSphereSurgeryTraceOpenGluing
import Uniruledness.AbelianCover.OpenOverlapSmoothHeight
import Uniruledness.AbelianCover.TwoSphereSurgeryTraceCompactBand

/-! Gluing the regular product exterior to the quadratic handle
constructs a smooth trace of the prescribed framed two-sphere surgery. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ
private abbrev Core := sphere (0 : Euc 3) 1
private abbrev Belt := sphere (0 : Euc 4) 1
private abbrev OutsideModel := ℝ × Euc 6
private abbrev HandleModel := Euc 3 × Euc 4

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (Euc 6) M] [IsManifold (J (Euc 6)) ∞ M]

private theorem twoSphereTraceQuadratic_contDiff : ContDiff ℝ ∞ (quadraticMorseFunction : HandleModel → ℝ) :=
  ((contDiff_norm_sq ℝ).comp contDiff_snd).sub ((contDiff_norm_sq ℝ).comp contDiff_fst)

set_option maxHeartbeats 16500000 in
set_option synthInstance.maxHeartbeats 310000 in
/-- A prescribed two-sphere surgery has a smooth trace height with a
single critical point in the quadratic handle. The two pieces are
glued at the same height and squared radius. -/
theorem exists_twoSphereSurgery_morseTrace_height
    (p₀ : Core) (q : Belt) {τ l u a b : ℝ} (hτ : 0 < τ) (hl₀ : l < 0) (hu₀ : 0 < u)
    (ha : 0 < a) (hab : a < b) (hl : -(τ + 2 * a ^ 2) ≤ l) (hu : u ≤ τ + 2 * a ^ 2)
    (ρ : M → ℝ) (hρ : Continuous ρ)
    (e : OpenPartialHomeomorph (⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩ : Opens M)
      (twoSphereSurgeryCap b))
    (hES : e.source = {x | ρ x.val < b}) (hET : e.target = {y | a < ‖y.val.1‖})
    (hRadial : ∀ x ∈ e.source, ρ x.val = ‖(e x).val.1‖) :
    letI := twoSphereSurgeryCapEuclideanChartedSpace b
    ∀ (_he : ContMDiffOn (J (Euc 6)) (J (Euc 6)) ∞ e e.source)
      (_hei : ContMDiffOn (J (Euc 6)) (J (Euc 6)) ∞ e.symm e.target),
      let A := τ + 2 * a ^ 2
      let B := τ + 2 * b ^ 2
      let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
      let X := circleSurgeryTraceOutside U l u
      let Y := twoSphereSurgeryTraceHandle l u B
      let r := fun x : X => τ + 2 * ρ x.val.2.val ^ 2
      let s := fun y : Y => quadraticMorseSquaredRadius y.val
      letI : ChartedSpace (OutsideModel) (ℝ × U) := productSelfChartedSpace
      letI : ChartedSpace (OutsideModel) Y := realLinearChartedSpace (twoSphereSurgeryTraceHandleCoordinates)
      ∃ (G : OpenPartialHomeomorph X Y)
        (_hG : ContMDiffOn (J (OutsideModel)) (J (OutsideModel)) ∞ G G.source)
        (_hGi : ContMDiffOn (J (OutsideModel)) (J (OutsideModel)) ∞ G.symm G.target),
        letI := openOverlapChartedSpace (E := OutsideModel) G
        T2Space (OpenOverlapGlue G) ∧
        G.source = r ⁻¹' Iio B ∧ G.target = s ⁻¹' Ioi A ∧
        (∀ x ∈ G.source, s (G x) = r x ∧
          (x.val.1 = τ → (G x).val = (positiveQuadraticMorseLevel τ hτ (e x.val.2).val).val) ∧
          (x.val.1 = -τ → (G x).val = (negativeQuadraticMorseLevel τ hτ
            (((logarithmicPolarHomeomorph p₀).symm (e x.val.2).val.1).2,
              ‖(e x.val.2).val.1‖ • (e x.val.2).val.2.val)).val)) ∧
        ∃ (y₀ : Y) (F : OpenOverlapGlue G → ℝ), y₀.val = 0 ∧
          ContMDiff (J (OutsideModel)) R ∞ F ∧
          (∀ x, F (openOverlapGlueInl G x) = x.val.1) ∧
          (∀ y, F (openOverlapGlueInr G y) = quadraticMorseFunction y.val) ∧
          {z | mfderiv (J (OutsideModel)) R F z = 0} = {openOverlapGlueInr G y₀} ∧
          ∀ lo hi : ℝ, l < lo → hi < u → IsCompact (F ⁻¹' Icc lo hi) := by
  let := twoSphereSurgeryCapEuclideanChartedSpace b
  intro he hei A B U X Y r s
  have hU : Nonempty U := ⟨e.symm ⟨(0, q), by
    change ‖(0 : Euc 3)‖ < b
    simpa using ha.trans hab⟩⟩
  let := hU
  let : ChartedSpace (OutsideModel) (ℝ × U) := productSelfChartedSpace
  let : IsManifold (J (OutsideModel)) ∞ (ℝ × U) := by
    rw [show J (OutsideModel) = (J ℝ).prod (J (Euc 6)) from modelWithCornersSelf_prod]
    exact IsManifold.prod ℝ U
  let := realLinearChartedSpace (M := Y) (twoSphereSurgeryTraceHandleCoordinates)
  let := realLinearChartedSpace_isManifold (M := Y) (n := ∞) (twoSphereSurgeryTraceHandleCoordinates)
  obtain ⟨G, hES', hET', hMatch, hG, hGi⟩ :=
    exists_twoSphereSurgeryTrace_open_overlap p₀ q hτ hl₀ hu₀ ha hab hl hu (ρ ∘ Subtype.val)
      (fun x : U => x.property) e hES hET hRadial he hei
  let := openOverlapChartedSpace (E := OutsideModel) G
  let := openOverlapGlue_isManifold G hG hGi
  let f (x : ℝ × U) := x.1
  let f₀ (x : X) := x.val.1
  let g₀ (y : Y) := quadraticMorseFunction y.val
  have hf : ContMDiff (J (OutsideModel)) R ∞ f := by
    rw [show J (OutsideModel) = (J ℝ).prod (J (Euc 6)) from modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hf₀ : ContMDiff (J (OutsideModel)) R ∞ f₀ := hf.comp contMDiff_subtype_val
  let DY := diffeomorphToRealLinearChartedSpace (M := Y) (n := ∞) (twoSphereSurgeryTraceHandleCoordinates)
  have hg : ContMDiff (J (HandleModel)) R ∞ (quadraticMorseFunction : HandleModel → ℝ) :=
    twoSphereTraceQuadratic_contDiff.contMDiff
  have hYLocal : IsLocalDiffeomorph (J (OutsideModel)) (J (HandleModel)) ∞
      (Subtype.val : Y → HandleModel) :=
    fun y => (DY.symm.isLocalDiffeomorph y).comp _ _
      (isLocalDiffeomorph_opensInclusion (I := J (HandleModel)) Y (DY.symm y))
  have hg₀ : ContMDiff (J (OutsideModel)) R ∞ g₀ := hg.comp hYLocal.contMDiff
  obtain ⟨F, hF, hLeft, hRight, hCrit⟩ :=
    openOverlapGlue_exists_smoothHeight G hG hGi f₀ g₀ hf₀ hg₀ (fun x hx => (hMatch x hx).1.symm)
  have hr : Continuous r :=
    continuous_const.add (continuous_const.mul ((hρ.comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).pow 2))
  have hs : Continuous s :=
    ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)).comp continuous_subtype_val
  have hHaus : T2Space (OpenOverlapGlue G) :=
    openOverlapGlue_t2Space (isClosed_overlapGraph_of_radialStrip G r s hr hs B
      (fun y => y.property.2) hES' (fun x hx => (hMatch x hx).2.1.symm))
  have hB : 0 < B := by dsimp [B]; nlinarith [sq_nonneg b]
  let y₀ : Y := ⟨0, by
    have hH : quadraticMorseFunction (0 : HandleModel) = 0 := by simp [quadraticMorseFunction]
    have hS : quadraticMorseSquaredRadius (0 : HandleModel) = 0 := by simp [quadraticMorseSquaredRadius]
    exact ⟨hH.symm ▸ ⟨hl₀, hu₀⟩, hS.symm ▸ hB⟩⟩
  have hNoCrit (z : ℝ × U) : mfderiv (J (OutsideModel)) R f z ≠ 0 := by
    intro h
    have hFst : (mfderiv (J (OutsideModel)) R Prod.fst z : OutsideModel →L[ℝ] ℝ) =
        ContinuousLinearMap.fst ℝ ℝ (Euc 6) := by
      rw [show J (OutsideModel) = (J ℝ).prod (J (Euc 6)) from modelWithCornersSelf_prod]
      exact mfderiv_fst
    have hD : (ContinuousLinearMap.fst ℝ ℝ (Euc 6)) = 0 := hFst.symm.trans h
    exact one_ne_zero (DFunLike.congr_fun hD (1, 0))
  have hX : {x | mfderiv (J (OutsideModel)) R f₀ x = 0} = (∅ : Set X) := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun x hx => hNoCrit x.val ((smoothHeight_critical_iff_in_localDiffeomorph_piece
      (fun _ => rfl) (isLocalDiffeomorph_opensInclusion (I := J (OutsideModel)) X) hf x).mpr hx)
  have hY : {y | mfderiv (J (OutsideModel)) R g₀ y = 0} = ({y₀} : Set Y) := by
    ext y
    have hLoc := smoothHeight_critical_iff_in_localDiffeomorph_piece (fun _ => rfl) hYLocal hg y
    change mfderiv (J (OutsideModel)) R g₀ y = 0 ↔ y = y₀
    rw [← hLoc, mfderiv_eq_fderiv]
    exact (quadraticMorseFunction_fderiv_zero_iff y.val).trans
      ⟨fun h => Subtype.ext (show y.val = y₀.val from h),
        fun h => (congrArg Subtype.val h : y.val = y₀.val)⟩
  refine ⟨G, hG, hGi, hHaus, hES', hET', fun x hx => (hMatch x hx).2,
    y₀, F, rfl, hF, hLeft, hRight, ?_, ?_⟩
  · rw [hCrit, hX, hY, image_empty, empty_union, image_singleton]
  · exact isCompact_twoSphereSurgeryTrace_heightBand hτ ha hab ρ hρ G hES' hET'
      (fun x hx => (hMatch x hx).2.1) F hLeft hRight

end

end Uniruledness.AbelianCover
