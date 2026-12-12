import Uniruledness.AbelianCover.CompactSupportCoordinateStokes
import Uniruledness.AbelianCover.FiniteAtlasTopFormIntegral

/-!
# Stokes' theorem for a finite holomorphic atlas
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ContDiff Topology

noncomputable section

variable {M E ι : Type*} [TopologicalSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
  {μ : Measure E} [IsAddHaarMeasure μ]

omit [TopologicalSpace M] [CompactSpace M] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [Fintype ι] in
/-- A continuous chart density supported in a compact subset of the chart is integrable. -/
theorem integrableOn_of_continuousOn_compact_support {f : E → ℝ} {U K : Set E}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hCont : ContinuousOn f U) (hZero : ∀ x ∈ U, x ∉ K → f x = 0) :
    IntegrableOn f U μ := by
  rw [← union_sdiff_cancel hKU, integrableOn_union]
  refine ⟨(hCont.mono hKU).integrableOn_compact hK, ?_⟩
  have hEq : EqOn f (fun _ => 0) (U \ K) := fun x hx => hZero x hx.1 hx.2
  exact (integrableOn_congr_fun hEq (hU.measurableSet.diff hK.measurableSet)).mpr integrableOn_zero

omit [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [Fintype ι] in
/-- A continuous density multiplied by a subordinate chart weight
is integrable on that chart of a compact space. -/
theorem integrableOn_weightedChartDensity (c : OpenPartialHomeomorph M E)
    (p : M → ℝ) (f : E → ℝ) (hpSupp : tsupport p ⊆ c.source)
    (hpCont : ContinuousOn (fun x => p (c.symm x)) c.target) (hf : ContinuousOn f c.target) :
    IntegrableOn (fun x => p (c.symm x) * f x) c.target μ := by
  let K := c '' tsupport p
  have hK : IsCompact K := (isClosed_tsupport p).isCompact.image_of_continuousOn
    (c.continuousOn.mono hpSupp)
  have hKU : K ⊆ c.target := image_subset_iff.mpr (c.mapsTo.mono hpSupp Subset.rfl)
  refine integrableOn_of_continuousOn_compact_support c.open_target hK hKU (hpCont.mul hf) ?_
  intro x hx hNot
  have hOutside : c.symm x ∉ tsupport p := fun h => hNot ⟨c.symm x, h, c.right_inv hx⟩
  rw [image_eq_zero_of_notMem_tsupport hOutside, zero_mul]

/-- The integral of a compatible continuous top form is independent of
the finite continuous subordinate partition used to compute it. -/
theorem finiteAtlasContinuousTopFormIntegral_eq {J κ : Type*} [Fintype J] [DecidableEq J] [Fintype κ]
    (b : Module.Basis J ℝ E) (c : ι → OpenPartialHomeomorph M E) (d : κ → OpenPartialHomeomorph M E)
    (A : ι → κ → E → E →L[ℂ] E) (p : ι → M → ℝ) (q : κ → M → ℝ)
    (η : ι → E → E [⋀^J]→L[ℝ] ℝ) (θ : κ → E → E [⋀^J]→L[ℝ] ℝ)
    (hpOne : ∀ x, ∑ i, p i x = 1) (hqOne : ∀ x, ∑ j, q j x = 1)
    (hpSupp : ∀ i, tsupport (p i) ⊆ (c i).source) (hqSupp : ∀ j, tsupport (q j) ⊆ (d j).source)
    (hpCont : ∀ i, Continuous (p i)) (hqCont : ∀ j, Continuous (q j))
    (hη : ∀ i, ContinuousOn (fun x => η i x b) (c i).target)
    (hθ : ∀ j, ContinuousOn (fun x => θ j x b) (d j).target)
    (hDeriv : ∀ i j, ∀ x ∈ ((c i).symm.trans (d j)).source,
      HasFDerivAt ((c i).symm.trans (d j)) (A i j x) x)
    (hForm : ∀ i j, ∀ x ∈ ((c i).symm.trans (d j)).source,
      η i x = (θ j (((c i).symm.trans (d j)) x)).compContinuousLinearMap ((A i j x).restrictScalars ℝ)) :
    (∑ i, ∫ x in (c i).target, p i ((c i).symm x) * η i x b ∂μ) =
      ∑ j, ∫ x in (d j).target, q j ((d j).symm x) * θ j x b ∂μ := by
  apply finiteAtlasTopFormIntegral_eq b c d A p q η θ hpOne hqOne
    (fun i _ hx => hpSupp i (subset_closure hx)) (fun j _ hx => hqSupp j (subset_closure hx)) hDeriv hForm
  · intro i j
    apply integrableOn_weightedChartDensity (c i) (p i * q j) (fun x => η i x b)
      (tsupport_mul_subset_left.trans (hpSupp i))
    · exact ((hpCont i).mul (hqCont j)).comp_continuousOn (c i).symm.continuousOn
    · exact hη i
  · intro i j
    apply integrableOn_weightedChartDensity (d j) (p i * q j) (fun x => θ j x b)
      (tsupport_mul_subset_right.trans (hqSupp j))
    · exact ((hpCont i).mul (hqCont j)).comp_continuousOn (d j).symm.continuousOn
    · exact hθ j

omit [TopologicalSpace M] [CompactSpace M] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
private theorem continuousOn_extDeriv_apply {n : ℕ} {form : E → E [⋀^Fin n]→L[ℝ] ℝ}
    {U : Set E} (hU : IsOpen U) (hForm : ContDiffOn ℝ 1 form U) (v : Fin (n + 1) → E) :
    ContinuousOn (fun x => extDeriv form x v) U := by
  let L := (ContinuousAlternatingMap.apply ℝ E ℝ v).comp
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ)
  change ContinuousOn (L ∘ fderiv ℝ form) U
  exact L.continuous.comp_continuousOn (hForm.continuousOn_fderiv_of_isOpen hU le_rfl)

/-- A smooth form on a compact holomorphic atlas with no boundary
has integral zero after exterior differentiation. The integral uses
a finite partition of unity subordinate to the chart sources. -/
theorem finiteHolomorphicAtlas_integral_extDeriv_eq_zero {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℝ E) (c : ι → OpenPartialHomeomorph M E)
    (A : ι → ι → E → E →L[ℂ] E) (p : ι → M → ℝ)
    (form : ι → E → E [⋀^Fin n]→L[ℝ] ℝ)
    (hpOne : ∀ y, ∑ i, p i y = 1)
    (hpSupp : ∀ i, tsupport (p i) ⊆ (c i).source)
    (hpSmooth : ∀ i j, ContDiffOn ℝ 1 (fun x => p j ((c i).symm x)) (c i).target)
    (hSmooth : ∀ i, ContDiffOn ℝ 1 (form i) (c i).target)
    (hTrans : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source,
      ContDiffAt ℂ 2 ((c i).symm.trans (c j)) x)
    (hDeriv : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source,
      HasFDerivAt ((c i).symm.trans (c j)) (A i j x) x)
    (hForm : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source,
      form i x = (form j (((c i).symm.trans (c j)) x)).compContinuousLinearMap
        ((A i j x).restrictScalars ℝ)) :
    (∑ i, ∫ x in (c i).target, p i ((c i).symm x) * extDeriv (form i) x b ∂μ) = 0 := by
  classical
  let α (i j : ι) (x : E) := p j ((c i).symm x) • form i x
  let β (i j : ι) := extDeriv (α i j)
  let K (i : ι) := c i '' tsupport (p i)
  have hK (i : ι) : IsCompact (K i) :=
    (IsClosed.isCompact (isClosed_tsupport (p i))).image_of_continuousOn
      ((c i).continuousOn.mono (hpSupp i))
  have hTarget (i : ι) : K i ⊆ (c i).target :=
    image_subset_iff.mpr ((c i).mapsTo.mono (hpSupp i) Subset.rfl)
  have hOutside (i : ι) (x : E) (hx : x ∈ (c i).target) (hNot : x ∉ K i) :
      (c i).symm x ∉ tsupport (p i) := by
    intro h
    exact hNot ⟨(c i).symm x, h, (c i).right_inv hx⟩
  have hα (i j : ι) : ContDiffOn ℝ 1 (α i j) (c i).target :=
    (hpSmooth i j).smul (hSmooth i)
  have hβ (i j : ι) : ContinuousOn (fun x => β i j x b) (c i).target :=
    continuousOn_extDeriv_apply (c i).open_target (hα i j) b
  have hβZero (i j : ι) (x : E) (hx : x ∈ (c i).target)
      (hNot : (c i).symm x ∉ tsupport (p j)) : β i j x = 0 := by
    have hNear : α i j =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [((c i).symm.continuousAt hx).eventually
        (notMem_tsupport_iff_eventuallyEq.mp hNot)] with y hy
      change p j ((c i).symm y) = 0 at hy
      simp [α, hy]
    change extDeriv (α i j) x = 0
    rw [hNear.extDeriv_eq]
    rw [extDeriv, fderiv_fun_const, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ)
  have hIntC (i j : ι) :
      IntegrableOn (fun x => p i ((c i).symm x) * β i j x b) (c i).target μ := by
    refine integrableOn_of_continuousOn_compact_support (c i).open_target (hK i) (hTarget i)
      ((hpSmooth i i).continuousOn.mul (hβ i j)) ?_
    intro x hx hn
    have hp : p i ((c i).symm x) = 0 := by
      by_contra h
      exact hOutside i x hx hn (subset_tsupport (p i) h)
    simp [hp]
  have hIntD (i j : ι) :
      IntegrableOn (fun x => p i ((c j).symm x) * β j j x b) (c j).target μ := by
    refine integrableOn_of_continuousOn_compact_support (c j).open_target (hK j) (hTarget j)
      ((hpSmooth j i).continuousOn.mul (hβ j j)) ?_
    intro x hx hn
    simp [hβZero j j x hx (hOutside j x hx hn)]
  have hExpand (i : ι) (x : E) (hx : x ∈ (c i).target) :
      extDeriv (form i) x = ∑ j, β i j x := by
    have hSum : (fun y => ∑ j, α i j y) = form i := by
      funext y
      simp only [α, ← Finset.sum_smul, hpOne, one_smul]
    conv_lhs => rw [← hSum]
    unfold extDeriv
    rw [fderiv_fun_sum (fun j _ => (hα i j).differentiableOn (by norm_num) x hx
      |>.differentiableAt ((c i).open_target.mem_nhds hx))]
    simp only [β, extDeriv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, _root_.map_sum]
  have hβCompat (i j : ι) (x : E) (hx : x ∈ ((c i).symm.trans (c j)).source) :
      β i j x = (β j j (((c i).symm.trans (c j)) x)).compContinuousLinearMap
        ((A i j x).restrictScalars ℝ) := by
    let f := (c i).symm.trans (c j)
    have hIn : f x ∈ (c j).target := (f.map_source hx).1
    apply extDeriv_eq_pullback_on_chart f (fun z => (A i j z).restrictScalars ℝ)
      (α i j) (α j j) x hx ((hTrans i j x hx).restrict_scalars ℝ)
      ((hα j j).differentiableOn (by norm_num) _ hIn
        |>.differentiableAt ((c j).open_target.mem_nhds hIn))
      (fun z hz => (hDeriv i j z hz).restrictScalars ℝ)
    intro z hz
    have hSame : (c j).symm (f z) = (c i).symm z := (c j).left_inv hz.2
    unfold α
    rw [hSame, hForm i j z hz]
    rfl
  have hMove (i j : ι) :
      (∫ x in (c i).target, p i ((c i).symm x) * β i j x b ∂μ) =
      ∫ x in (c j).target, p i ((c j).symm x) * β j j x b ∂μ := by
    let w := (c j).source.indicator (p i)
    have hw : Function.support w ⊆ (c i).source ∩ (c j).source := by
      intro y hy
      have hj : y ∈ (c j).source := by
        by_contra hn
        exact hy (Set.indicator_of_notMem hn _)
      have hi : p i y ≠ 0 := by
        change w y ≠ 0 at hy
        simpa only [w, Set.indicator_of_mem hj] using hy
      exact ⟨hpSupp i (subset_tsupport (p i) hi), hj⟩
    have hEq := integral_weightedTopForm_eq_on_overlap (μ := μ) b (c i) (c j) (A i j) w
      (β i j) (β j j) hw (hDeriv i j) (hβCompat i j)
    calc
      _ = ∫ x in (c i).target, w ((c i).symm x) * β i j x b ∂μ := by
        apply setIntegral_congr_fun (c i).open_target.measurableSet
        intro x hx
        by_cases h : (c i).symm x ∈ (c j).source
        · simp [w, Set.indicator_of_mem h]
        · simp [hβZero i j x hx (fun hn => h (hpSupp j hn))]
      _ = ∫ x in (c j).target, w ((c j).symm x) * β j j x b ∂μ := hEq
      _ = _ := by
        apply setIntegral_congr_fun (c j).open_target.measurableSet
        intro x hx
        simp [w, Set.indicator_of_mem ((c j).map_target hx)]
  have hStokes (j : ι) : (∫ x in (c j).target, β j j x b ∂μ) = 0 := by
    apply setIntegral_extDeriv_apply_of_compactSubset (c j).open_target (hK j) (hTarget j) (hα j j)
    intro x hx hn
    have hp : p j ((c j).symm x) = 0 := by
      by_contra h
      exact hOutside j x hx hn (subset_tsupport (p j) h)
    simp [α, hp]
  calc
    _ = ∑ i, ∑ j, ∫ x in (c i).target, p i ((c i).symm x) * β i j x b ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← integral_finsetSum _ (fun j _ => hIntC i j)]
      apply setIntegral_congr_fun (c i).open_target.measurableSet
      intro x hx
      change p i ((c i).symm x) * extDeriv (form i) x b =
        ∑ j, p i ((c i).symm x) * β i j x b
      rw [hExpand i x hx]
      simp only [ContinuousAlternatingMap.sum_apply, Finset.mul_sum]
    _ = ∑ i, ∑ j, ∫ x in (c j).target, p i ((c j).symm x) * β j j x b ∂μ :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hMove i j))
    _ = ∑ j, ∑ i, ∫ x in (c j).target, p i ((c j).symm x) * β j j x b ∂μ := Finset.sum_comm
    _ = ∑ j, ∫ x in (c j).target, β j j x b ∂μ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← integral_finsetSum _ (fun i _ => hIntD i j)]
      apply setIntegral_congr_fun (c j).open_target.measurableSet
      intro x _
      change (∑ i, p i ((c j).symm x) * β j j x b) = β j j x b
      rw [← Finset.sum_mul, hpOne, one_mul]
    _ = 0 := by simp [hStokes]

end

end Uniruledness.AbelianCover
