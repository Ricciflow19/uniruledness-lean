import Uniruledness.AbelianCover.CompactHolomorphicStokes
import Uniruledness.AbelianCover.RealOneOneChartClasses

/-!
# Integration of real de Rham classes on a compact complex curve
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

variable {M I : Type*} [TopologicalSpace M] [CompactSpace M] [Fintype I]

private abbrev basis := Complex.basisOneI

variable (c : I → OpenPartialHomeomorph M ℂ) (p : I → M → ℝ)
  (hSupp : ∀ i, tsupport (p i) ⊆ (c i).source)
  (hSmooth : ∀ i j, ContDiffOn ℝ 1 (fun x => p j ((c i).symm x)) (c i).target)

private abbrev A (i j : I) (x : ℂ) :=
  fderiv ℂ ((c i).symm.trans (c j)) x

private abbrev C := closedChartTwoForms c (A c)

private def density (α : C c) (i : I) (x : ℂ) : ℝ :=
  p i ((c i).symm x) * α.val i x basis

include hSupp hSmooth in
omit [Fintype I] in
private theorem density_integrable (α : C c) (i : I) :
    IntegrableOn (density c p α i) (c i).target := by
  exact integrableOn_weightedChartDensity (c i) (p i) _ (hSupp i) (hSmooth i i).continuousOn
    ((ContinuousAlternatingMap.apply ℝ ℂ ℝ basis).continuous.comp_continuousOn
      ((smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible α) i).continuousOn))

private def closedCurveIntegral : C c →ₗ[ℝ] ℝ where
  toFun α := ∑ i, ∫ x in (c i).target, density c p α i x
  map_add' α β := by
    change (∑ i, ∫ x in (c i).target, density c p (α + β) i x) =
      (∑ i, ∫ x in (c i).target, density c p α i x) +
        ∑ i, ∫ x in (c i).target, density c p β i x
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← integral_add (density_integrable c p hSupp hSmooth α i) (density_integrable c p hSupp hSmooth β i)]
    apply setIntegral_congr_fun (c i).open_target.measurableSet
    intro x _
    simp only [density, Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply, mul_add]
  map_smul' r α := by
    change (∑ i, ∫ x in (c i).target, density c p (r • α) i x) =
      r * (∑ i, ∫ x in (c i).target, density c p α i x)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← integral_const_mul]
    apply setIntegral_congr_fun (c i).open_target.measurableSet
    intro x _
    simp only [density, Submodule.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, mul_left_comm (p i _)]

variable (hOne : ∀ q, ∑ i, p i q = 1)
  (hT : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ ((c i).symm.trans (c j)) x)

set_option maxHeartbeats 2000000 in
include hOne hT hSupp hSmooth in
private theorem closedCurveIntegral_eq_zero_of_exact (α : C c)
    (hα : α ∈ exactChartTwoForms c (A c)) :
    closedCurveIntegral c p hSupp hSmooth α = 0 := by
  obtain ⟨θ, hθ⟩ := hα
  change (∑ i, ∫ x in (c i).target, density c p α i x) = 0
  have h := finiteHolomorphicAtlas_integral_extDeriv_eq_zero (μ := (volume : Measure ℂ)) (n := 1)
    basis c (A c) p θ.val hOne hSupp hSmooth
    (fun i => (smoothCompatibleChartForms_smooth θ.property i).of_le (by simp))
    (fun i j x hx => (hT i j x hx).contDiffAt)
    (fun i j x hx => (hT i j x hx).differentiableAt.hasFDerivAt)
    (smoothCompatibleChartForms_pullback θ.property)
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  apply setIntegral_congr_fun (c i).open_target.measurableSet
  intro x hx
  simp only [density, hθ i x hx]

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Integration against the complex orientation descends to real de Rham classes. -/
def complexCurveDeRhamIntegral : AtlasDeRhamTwo c (A c) →ₗ[ℝ] ℝ := by
  let B : C c →ₗ[ℝ] ℝ := closedCurveIntegral c p hSupp hSmooth
  let D : Submodule ℝ (C c) := exactChartTwoForms c (A c)
  have hKer : D ≤ LinearMap.ker B := by
    intro α hα
    change B α = 0
    exact closedCurveIntegral_eq_zero_of_exact c p hSupp hSmooth hOne hT α hα
  exact Submodule.liftQ (R := ℝ) (M := C c) D (τ₁₂ := RingHom.id ℝ) B hKer

/-- The period of a concrete representative is its finite chart integral. -/
theorem complexCurveDeRhamIntegral_mk (α : C c) :
    complexCurveDeRhamIntegral c p hSupp hSmooth hOne hT (Submodule.Quotient.mk α) =
      ∑ i, ∫ x in (c i).target, p i ((c i).symm x) * α.val i x basis :=
  rfl

include hSupp hSmooth in
omit [Fintype I] in
private theorem density_integral_pos (α : C c) (i : I)
    (hNonneg : ∀ x ∈ (c i).target, 0 ≤ density c p α i x)
    (x : ℂ) (hx : x ∈ (c i).target) (hPos : 0 < density c p α i x) :
    0 < ∫ y in (c i).target, density c p α i y := by
  have hMeas := (c i).open_target.measurableSet
  have hCont : ContinuousOn (density c p α i) (c i).target :=
    (hSmooth i i).continuousOn.mul
      ((ContinuousAlternatingMap.apply ℝ ℂ ℝ basis).continuous.comp_continuousOn
        ((smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible α) i).continuousOn))
  have hAE : 0 ≤ᵐ[volume.restrict (c i).target] density c p α i := by
    filter_upwards [ae_restrict_mem hMeas] with y hy
    exact hNonneg y hy
  apply (setIntegral_pos_iff_support_of_nonneg_ae hAE (density_integrable c p hSupp hSmooth α i)).mpr
  obtain ⟨U, hU, hxU, hSub⟩ := _root_.continuousOn_iff.mp hCont x hx (Ioi 0) isOpen_Ioi hPos
  have hOpen : IsOpen (U ∩ (c i).target) := hU.inter (c i).open_target
  have hNZ : (U ∩ (c i).target).Nonempty := ⟨x, hxU, hx⟩
  have hInc : U ∩ (c i).target ⊆ Function.support (density c p α i) ∩ (c i).target :=
    fun y hy => ⟨(hSub hy).ne', hy.2⟩
  exact (hOpen.measure_pos (μ := volume) hNZ).trans_le (measure_mono hInc)

/-- A nonnegative two-form has strictly positive integral if it is positive
at a point with a positive subordinate weight. -/
theorem complexCurveDeRhamIntegral_pos_of_density (α : C c) (hWeight : ∀ i q, 0 ≤ p i q)
    (hNonneg : ∀ i x, x ∈ (c i).target → 0 ≤ α.val i x basis)
    (i : I) (x : ℂ) (hx : x ∈ (c i).target)
    (hWeightPos : 0 < p i ((c i).symm x)) (hPos : 0 < α.val i x basis) :
    0 < complexCurveDeRhamIntegral c p hSupp hSmooth hOne hT (Submodule.Quotient.mk α) := by
  classical
  have hD (j : I) (y : ℂ) (hy : y ∈ (c j).target) : 0 ≤ density c p α j y :=
    mul_nonneg (hWeight j _) (hNonneg j y hy)
  rw [complexCurveDeRhamIntegral_mk]
  have hAt := density_integral_pos c p hSupp hSmooth α i (hD i) x hx (mul_pos hWeightPos hPos)
  exact hAt.trans_le (Finset.single_le_sum
    (fun j _ => setIntegral_nonneg (c j).open_target.measurableSet (hD j)) (Finset.mem_univ i))

end

end Uniruledness.AbelianCover
