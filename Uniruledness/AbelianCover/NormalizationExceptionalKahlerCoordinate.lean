import Uniruledness.AbelianCover.NormalizationAnalyticChernCoordinates

/-!
# Positivity of the first toric coefficient from exceptional sheets
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry ContinuousAlternatingMap MeasureTheory Set Uniruledness.AppendixA
open scoped BigOperators ContDiff

noncomputable section

local instance exceptionalKahlerBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance exceptionalKahlerBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ
local instance exceptionalKahlerBoundaryCompact : CompactSpace toricRayZeroComplexPoints :=
  toricRayZeroComplexPoints_compactSpace

private abbrev B := toricRayZeroComplexPoints
private abbrev X := Fin 2 → ℂ
private abbrev V := Fin 3 → ℂ
private abbrev G := ULift CoverCharacter
private abbrev c (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart
private abbrev A (R : NormalizationExceptionalDivisorAtlas) := holomorphicAtlasDerivative (c R)
private abbrev Coh (R : NormalizationExceptionalDivisorAtlas) := AtlasDeRhamTwo (c R) (A R)

namespace ExceptionalSheetBoundaryAtlas

variable {R : NormalizationExceptionalDivisorAtlas} {a : G} (F : ExceptionalSheetBoundaryAtlas R a)

private abbrev d (i : F.indices) := (F.data i).restrictionChart
private abbrev w (i : F.indices) := R.boundarySheetWeight a i.val

private theorem ambient_transition (i j : R.indices) (x : V) (hx : x ∈ ((c R i).symm.trans (c R j)).source) :
    AnalyticAt ℂ ((c R i).symm.trans (c R j)) x :=
  (R.analyticChart i).transition_analyticAt (R.analyticChart j) x hx.1 hx.2

set_option maxRecDepth 3072 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On any exceptional sheet a Kähler class has strictly negative pairing
with the raw hyperplane curvature, which represents minus (4πP). -/
theorem boundaryHyperplanePairing_neg_of_kahler {α : Coh R} (hα : α ∈ kahlerChartClasses (c R) (A R)) :
    F.boundaryHyperplanePairing α < 0 := by
  obtain ⟨η, hJ, hPos, rfl⟩ := hα
  let f (q : B) := ((R.sheetHomeomorph a).symm q).val
  let β := linearChartRestrictionClosedTwoForms (f := f) Subtype.val F.tangentInclusion
    F.tangentInclusion_in_chart ambient_transition F.transition_analyticAt η
  let b := toricProjectiveRealBasis
  let Ω := F.projectiveCurvature
  have hRaw : F.restrictDeRhamTwo (Submodule.Quotient.mk η) = Submodule.Quotient.mk β := rfl
  change ((4 * Real.pi) ^ 2)⁻¹ *
    F.surfacePairing b (F.restrictDeRhamTwo (Submodule.Quotient.mk η))
      (F.boundaryDeRhamTwo (liftCoordinates ⟨1, 0, 0⟩)) < 0
  rw [hRaw, F.boundaryP_eq_mk_projectiveCurvature, surfacePairing, atlasSurfaceCurvaturePairing_mk]
  apply mul_neg_of_pos_of_neg (by positivity)
  let Θ := closedChartTwoForms_mixedWedge β Ω
  let ρ (i : F.indices) (x : X) := w F i ((d F i).symm x) * Θ.val i x b
  have hW (i : F.indices) (x : X) (hx : x ∈ (d F i).target) : Θ.val i x b < 0 := by
    let L := F.tangentInclusion i
    have hL : Function.Injective L := by
      intro v u hv
      have hv' : (v, (0 : ℂ)) = (u, (0 : ℂ)) :=
        (rayZeroNormalProductEquiv (F.data i).index).symm.injective hv
      exact congrArg Prod.fst hv'
    have hy := (F.tangentInclusion_in_chart i x hx).1
    have hApply (u v : X) : β.val i x ![u, v] = η.val i.val (L x) ![L u, L v] := by
      change η.val i.val (L x) ((L.restrictScalars ℝ) ∘ ![u, v]) = _
      congr 1
      funext k
      fin_cases k <;> rfl
    have hJS (u v : X) : β.val i x ![Complex.I • u, Complex.I • v] = β.val i x ![u, v] := by
      rw [hApply, hApply, map_smul, map_smul]
      exact hJ i.val (L x) hy (L u) (L v)
    have hPS : PositiveOnComplexLines (β.val i x) := by
      intro u hu
      rw [hApply, map_smul]
      exact hPos i.val (L x) hy _ (fun hu₀ => hu (hL (hu₀.trans L.map_zero.symm)))
    exact toricRayZeroProjectiveCurvature_wedge_neg x (β.val i x) hJS hPS
  have hC (i : F.indices) : ContinuousOn (ρ i) (d F i).target :=
    (F.weight_smooth i i).continuousOn.mul
      ((continuous_eval_const (b : Fin 4 → X)).comp_continuousOn (smoothCompatibleChartForms_smooth Θ.property i).continuousOn)
  have hInt (i : F.indices) : IntegrableOn (ρ i) (d F i).target volume :=
    integrableOn_weightedChartDensity (d F i) (w F i) _ (F.weight_support i) (F.weight_smooth i i).continuousOn
      ((continuous_eval_const (b : Fin 4 → X)).comp_continuousOn (smoothCompatibleChartForms_smooth Θ.property i).continuousOn)
  have hNonpos (i : F.indices) (x : X) (hx : x ∈ (d F i).target) : ρ i x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (R.weight_nonneg _ _) (hW i x hx).le
  let q := toricRayZeroFullMeasureChart.symm 0
  have hSome : ∃ i : F.indices, 0 < w F i q := by
    by_contra! hn
    have hs := Finset.sum_nonpos (s := Finset.univ) fun i _ => hn i
    rw [F.weight_sum] at hs
    norm_num at hs
  obtain ⟨j, hj⟩ := hSome
  have hs : q ∈ (d F j).source := F.weight_support j (subset_tsupport _ hj.ne')
  let y := d F j q
  have hy : y ∈ (d F j).target := (d F j).map_source hs
  have hAt : ρ j y < 0 := by
    apply mul_neg_of_pos_of_neg _ (hW j y hy)
    rwa [(d F j).left_inv hs]
  have hOpen : IsOpen ((d F j).target ∩ (ρ j) ⁻¹' Set.Iio 0) :=
    (hC j).isOpen_inter_preimage (d F j).open_target isOpen_Iio
  have hNe : ((d F j).target ∩ (ρ j) ⁻¹' Set.Iio 0).Nonempty := ⟨y, hy, hAt⟩
  have hMeasure : 0 < (volume : Measure X) (Function.support (-ρ j) ∩ (d F j).target) :=
    (hOpen.measure_pos volume hNe).trans_le (measure_mono fun x hx => ⟨neg_ne_zero.mpr hx.2.ne, hx.1⟩)
  have hNeg : 0 < ∫ x in (d F j).target, (-ρ j) x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hInt j).neg).mpr hMeasure
    filter_upwards [ae_restrict_mem (d F j).open_target.measurableSet] with x hx
    exact neg_nonneg.mpr (hNonpos j x hx)
  have hStrict : (∫ x in (d F j).target, ρ j x) < 0 := by
    change 0 < ∫ x in (d F j).target, -(ρ j x) at hNeg
    rwa [integral_neg, Left.neg_pos_iff] at hNeg
  have hTerms (i : F.indices) : (∫ x in (d F i).target, ρ i x) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem (d F i).open_target.measurableSet] with x hx
    exact hNonpos i x hx
  change (∑ i, ∫ x in (d F i).target, ρ i x) < 0
  simpa only [Finset.sum_const_zero] using Finset.sum_lt_sum
    (f := fun i : F.indices => ∫ x in (d F i).target, ρ i x)
    (g := fun _ => (0 : ℝ)) (fun i _ => hTerms i)
    ⟨j, Finset.mem_univ j, hStrict⟩

end ExceptionalSheetBoundaryAtlas

namespace NormalizationExceptionalDivisorAtlas

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first toric coordinate of a Kähler class is strictly positive:
the sheet inequalities are (x-2u_a>0), and the (u_a) sum to zero. -/
theorem firstToricCoordinate_pos_of_kahler (R : NormalizationExceptionalDivisorAtlas)
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source, toricKummerCoverMap ℂ (hBranchRatio ℂ) (normalizationComplexPointSupport q) ∉
        rayBoundarySet ℂ 0) ∨ Nonempty (NormalizationRayZeroFrameData R i))
    {α : Coh R} (hα : α ∈ kahlerChartClasses (c R) (A R))
    (x y z : ℝ) (u : G → ℝ) (hu : ∑ a, u a = 0)
    (hCoords : (-4 * Real.pi) • α = R.adaptedToricBackground x y z + ∑ a, u a • R.curvatureClass a) :
    0 < x := by
  have hEach (a : G) : 0 < x - 2 * u a := by
    let F := Classical.choice (R.exceptionalSheetBoundaryAtlas_nonempty hAdapted a)
    let L := F.boundaryHyperplanePairing
    have h := congrArg L hCoords
    have hT : L (R.adaptedToricBackground x y z) = x := F.boundaryHyperplanePairing_toric x y z
    have hE (b : G) : L (R.curvatureClass b) = if b = a then -2 else 0 :=
      F.boundaryHyperplanePairing_exceptional hAdapted b
    simp only [map_add, map_smul, smul_eq_mul, _root_.map_sum, hT, hE] at h
    have hSum : (∑ b : G, u b * (if b = a then -2 else 0)) = -2 * u a := by
      rw [Finset.sum_eq_single a]
      · simp [mul_comm]
      · intro b _ hb
        simp [hb]
      · simp
    rw [hSum] at h
    have hNeg : L α < 0 := F.boundaryHyperplanePairing_neg_of_kahler hα
    have hProd := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num : (-4 : ℝ) < 0) Real.pi_pos) hNeg
    rw [h] at hProd
    linarith only [hProd]
  have hSum := Finset.sum_pos (s := (Finset.univ : Finset G)) (fun b _ => hEach b) Finset.univ_nonempty
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hu, mul_zero, sub_zero, Finset.sum_const, nsmul_eq_mul] at hSum
  exact pos_of_mul_pos_right hSum (Nat.cast_nonneg _)

end NormalizationExceptionalDivisorAtlas

end

end Uniruledness.AbelianCover
