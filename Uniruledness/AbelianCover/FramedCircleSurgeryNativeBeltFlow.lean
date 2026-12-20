import Uniruledness.AbelianCover.FramedCircleSurgeryMarkedMorseTrace
import Uniruledness.AbelianCover.OneMarkedPositiveMorseDiskFlow
import Uniruledness.AbelianCover.OpenParametrizationChart

/-! The native index-two surgery trace retains its exact outgoing
belt as the backward limiting sphere of its gradient-like flow. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ
private abbrev S := J (Fin 7 → ℝ)
private abbrev L := J (Fin 6 → ℝ)
private abbrev H := J (Euc 6)
private abbrev Belt := sphere (0 : Euc 5) 1
private abbrev OutsideModel := ℝ × Euc 6

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (Euc 6) M] [IsManifold H ∞ M]

/-- The exact outgoing belt of a circle surgery trace. -/
def nativeCircleSurgeryBelt
    {U : Type} [TopologicalSpace U] {b : ℝ} (hb : 0 < b)
    (e : OpenPartialHomeomorph U (circleSurgeryCap 4 b)) (q : Belt) : OpenOverlapGlue e :=
  openOverlapGlueInr e ⟨(0, q), by change ‖(0 : ℂ)‖ < b; simpa using hb⟩

/-- A native circle trace with the incoming and outgoing markings
and its exact backward limiting sphere at the outgoing level. -/
def HasFramedCircleSurgeryNativeBeltFlow (τ a : ℝ)
    (Y : Type) [TopologicalSpace Y] [ChartedSpace (Euc 6) Y] (belt : Belt → Y) : Prop :=
  ∃ (W : Type) (tW : TopologicalSpace W),
    letI := tW
    ∃ cW : ChartedSpace (Fin 7 → ℝ) W,
      letI := cW
      ∃ mW : IsManifold S ∞ W,
        letI := mW
        T2Space W ∧ SigmaCompactSpace W ∧
        ∃ (f : W → ℝ) (p : W) (A : CompactGradientLikeFlow (D := Fin 7 → ℝ) f),
          ContMDiff S R ∞ f ∧ f p = 0 ∧ {z | mfderiv S R f z = 0} = {p} ∧
          (∀ lo hi, -(τ + a ^ 2) < lo → hi < τ + a ^ 2 → IsCompact (f ⁻¹' Icc lo hi)) ∧
          (∀ z, f z ∈ Icc (-(τ + a ^ 2 / 2)) (τ + a ^ 2 / 2) → z ≠ p →
            (0 : ℝ) < mfderiv S R f z (A.field z)) ∧
          (∃ (K : OpenPartialHomeomorph W (ℂ × Euc 5)) (U : Set W),
            p ∈ K.source ∧ K p = 0 ∧
            ContMDiffOn S (J (ℂ × Euc 5)) ∞ K K.source ∧
            ContMDiffOn (J (ℂ × Euc 5)) S ∞ K.symm K.target ∧
            (∀ y ∈ K.source, f y = f p + quadraticMorseFunction (K y)) ∧
            IsOpen U ∧ p ∈ U ∧ U ⊆ K.source ∧
            ∀ y ∈ U, A.field y = morseChartGradientField K y) ∧
          ∃ (A₀ : RegularLevelAtlas (I := Fin 7) f (-τ) 6)
            (A₁ : RegularLevelAtlas (I := Fin 7) f τ 6),
            letI := A₀.chartedSpace
            letI := A₁.chartedSpace
            ∃ (_D₀ : M ≃ₘ^∞⟮H, L⟯ {x // f x = -τ})
              (D₁ : Y ≃ₘ^∞⟮H, L⟯ {x // f x = τ}),
              ∀ y : Y,
                Tendsto (fun t => A.flow ((D₁ y).val, t)) atBot (𝓝 p) ↔
                  y ∈ range belt

set_option maxHeartbeats 25000000 in
set_option synthInstance.maxHeartbeats 950000 in
/-- The two original marked levels and the exact outgoing belt
are realized in one smooth index-two Morse trace with a suitable
gradient-like flow. -/
theorem exists_framedCircleSurgery_native_belt_flow
    (T : FramedInteriorCircleTube H M 5) (q₀ : Belt)
    {τ a b : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hab : a < b) (hb : b < T.radius)
    (ρ : M → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (T.tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = T.tube '' (univ ×ˢ ball (0 : Euc 5) b))
    (e : OpenPartialHomeomorph (⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩ : Opens M)
      (circleSurgeryCap 4 b))
    (hES : e.source = {x | ρ x.val < b}) (hET : e.target = {y | a < ‖y.val.1‖})
    (hGraph : ∀ x y, x ∈ e.source ∧ e x = y ↔ FramedCircleAnnulusRel T a b x.val y.val) :
    letI := circleSurgeryCapEuclideanChartedSpace 4 b
    ∀ (he : ContMDiffOn H H ∞ e e.source) (hei : ContMDiffOn H H ∞ e.symm e.target),
      letI := openOverlapChartedSpace (E := Euc 6) e
      HasFramedCircleSurgeryNativeBeltFlow (M := M) τ a (OpenOverlapGlue e)
        (nativeCircleSurgeryBelt (ha.trans hab) e) := by
  let := circleSurgeryCapEuclideanChartedSpace 4 b
  intro he hei
  let := openOverlapChartedSpace (E := Euc 6) e
  unfold HasFramedCircleSurgeryNativeBeltFlow
  let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
  let : ChartedSpace OutsideModel (ℝ × U) := productSelfChartedSpace
  let : IsManifold (J OutsideModel) ∞ (ℝ × U) := by
    rw [show J OutsideModel = (J ℝ).prod H from modelWithCornersSelf_prod]
    exact IsManifold.prod ℝ U
  let Y := circleSurgeryTraceHandle 4 (-(τ + a ^ 2)) (τ + a ^ 2) (τ + 2 * b ^ 2)
  let : ChartedSpace OutsideModel Y := realLinearChartedSpace (circleSurgeryTraceHandleCoordinates 4)
  let : IsManifold (J OutsideModel) ∞ Y :=
    realLinearChartedSpace_isManifold (M := Y) (n := ∞) (circleSurgeryTraceHandleCoordinates 4)
  obtain ⟨G, hG, hGi, hHaus, y₀, f, h₀, _, _, hRight, _, hCompact, _, ht₁, _, H₁, _, _, _, hCap,
    hSigma, hf, hHeight, hCrit, _, _, A₀, A₁, D₀, D₁, _, hD₁⟩ :=
    exists_framedCircleSurgery_marked_morseTrace T q₀ hτ ha hab hb ρ hρ hRadius hBelow e hES hET hGraph he hei
  let W := OpenOverlapGlue G
  let tW : TopologicalSpace W := inferInstance
  let := openOverlapChartedSpace (E := OutsideModel) G
  let := openOverlapGlue_isManifold G hG hGi
  let DW := diffeomorphToRealLinearChartedSpace (M := W) (n := ∞) (circleSurgeryTraceRealCoordinates 4)
  let DY := diffeomorphToRealLinearChartedSpace (M := Y) (n := ∞) (circleSurgeryTraceHandleCoordinates 4)
  let cW := realLinearChartedSpace (M := W) (circleSurgeryTraceRealCoordinates 4)
  let := cW
  let mW := realLinearChartedSpace_isManifold (M := W) (n := ∞) (circleSurgeryTraceRealCoordinates 4)
  let := mW
  let : T2Space W := hHaus
  let : SigmaCompactSpace W := hSigma
  let := A₀.chartedSpace
  let := A₁.chartedSpace
  let j := openOverlapGlueInr G
  let p := j y₀
  obtain ⟨_, hLoc⟩ := openOverlapGlue_isLocalDiffeomorph_inclusions G hG hGi
  have hj : IsLocalDiffeomorph (J (ℂ × Euc 5)) S ∞ j :=
    fun y => ((DY.isLocalDiffeomorph y).comp _ _ (hLoc y)).comp _ _ (DW.isLocalDiffeomorph (j y))
  obtain ⟨K, hKS, hKT, hK, hKiMark, hpK, hK₀, hKSm, hKInv, hKQ⟩ :=
    exists_full_quadratic_chart_of_open_parametrization Y y₀ h₀ j hj
      (openOverlapGlueInr_isOpenEmbedding G).injective f (fun y => (hRight y).trans (zero_add _).symm)
  have hDisk (v : Euc 5) (hv : ‖v‖ ≤ Real.sqrt τ) : ((0 : ℂ), v) ∈ K.target := by
    rw [hKT]
    change quadraticMorseFunction ((0 : ℂ), v) ∈ Ioo (-(τ + a ^ 2)) (τ + a ^ 2) ∧
      quadraticMorseSquaredRadius ((0 : ℂ), v) < τ + 2 * b ^ 2
    have hvSq := (sq_le_sq₀ (norm_nonneg v) (Real.sqrt_nonneg τ)).mpr hv
    rw [Real.sq_sqrt hτ.le] at hvSq
    simp only [quadraticMorseFunction, quadraticMorseSquaredRadius, norm_zero, zero_pow (show (2 : ℕ) ≠ 0 by decide),
      sub_zero, zero_add]
    exact ⟨⟨by nlinarith [sq_nonneg ‖v‖, sq_pos_of_pos ha], by linarith [sq_pos_of_pos ha]⟩,
      by linarith [sq_pos_of_pos (ha.trans hab)]⟩
  let l := -(τ + 3 * a ^ 2 / 4)
  let u := τ + 3 * a ^ 2 / 4
  let l' := -(τ + a ^ 2 / 2)
  let u' := τ + a ^ 2 / 2
  have hA₂ := sq_pos_of_pos ha
  have hCrit' (x : W) (_ : f x ∈ Icc l u) (hx : mfderiv S R f x = 0) : x = p := by
    have hx' : x ∈ {z | mfderiv S R f z = 0} := hx
    rw [hCrit] at hx'
    exact mem_singleton_iff.mp hx'
  obtain ⟨A, hPos, ⟨V, hV, hpV, hVK, hVMatch, _⟩, hBackward⟩ :=
    exists_singleMorseBand_flow_preserving_positive_disk f hf
      (p := p) (l := l) (l' := l') (u' := u') (u := u)
      (by dsimp [l, l']; linarith) (by dsimp [u, u']; linarith)
      (by rw [hHeight]; dsimp [l']; linarith)
      (Real.sqrt_pos.mpr hτ) (by rw [hHeight, Real.sq_sqrt hτ.le]; dsimp [u']; linarith)
      (hCompact l u (by dsimp [l]; linarith) (by dsimp [u]; linarith))
      hCrit' K hpK hK₀ hKSm hKInv hKQ hDisk
  refine ⟨W, tW, cW, mW, hHaus, hSigma, f, p, A, hf, hHeight, hCrit, hCompact, hPos,
    ⟨K, V, hpK, hK₀, hKSm, hKInv, hKQ, hV, hpV, hVK, hVMatch⟩,
    A₀, A₁, D₀, D₁, ?_⟩
  intro y
  have h := hBackward (D₁ y).val (by rw [hHeight, Real.sq_sqrt hτ.le, zero_add]; exact (D₁ y).property)
  rw [h]
  have hMark (q : Belt) :
      (D₁ (nativeCircleSurgeryBelt (ha.trans hab) e q)).val = K.symm (0, Real.sqrt τ • q.val) := by
    let z : circleSurgeryCap 4 b := ⟨(0, q), by change ‖(0 : ℂ)‖ < b; simpa using ha.trans hab⟩
    let v := (circleSurgeryTraceUpperHandleLevel hτ (ha.trans hab) ht₁ z).val
    have hZ : v.val = ((0 : ℂ), Real.sqrt τ • q.val) := by
      change ((0 : ℂ), Real.sqrt (τ + ‖(0 : ℂ)‖ ^ 2) • q.val) = _
      simp
    change (D₁ (openOverlapGlueInr e z)).val = _
    rw [hD₁, hCap]
    exact hZ ▸ (hKiMark v).symm
  constructor
  · rintro ⟨v, hv, hEq⟩
    have hr := Real.sqrt_pos.mpr hτ
    let q : Belt := ⟨(Real.sqrt τ)⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hv, inv_mul_cancel₀ hr.ne'])⟩
    have hq : Real.sqrt τ • q.val = v := by
      change Real.sqrt τ • (Real.sqrt τ)⁻¹ • v = v
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    refine ⟨q, D₁.injective (Subtype.ext ?_)⟩
    exact (hMark q).trans ((congrArg (fun z : Euc 5 => K.symm (0, z)) hq).trans hEq.symm)
  · rintro ⟨q, rfl⟩
    refine ⟨Real.sqrt τ • q.val, ?_, hMark q⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mem_sphere_zero_iff_norm.mp q.property, mul_one]

end

end Uniruledness.AbelianCover
