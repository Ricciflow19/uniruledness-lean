import Uniruledness.AbelianCover.SmoothRegularFiberChart
import Mathlib.MeasureTheory.Function.Jacobian

/-! For equally many equations and auxiliary variables,
parameters admitting a singular solution of a regular family
form a null set. -/

namespace Uniruledness.AbelianCover

open Filter Function MeasureTheory MeasureTheory.Measure Module Set Topology
open scoped ContDiff

noncomputable section

variable {P X F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace P] [BorelSpace P]

private abbrev vertical := ContinuousLinearMap.inr ℝ P X
private abbrev horizontal := ContinuousLinearMap.fst ℝ P X

set_option maxHeartbeats 5800000 in
private theorem measure_projection_eq_zero_near_regular_fiber_point
    (μ : Measure P) [IsAddHaarMeasure μ] (f : P × X → F)
    {U : Set (P × X)} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {S : Set (P × X)} (hZero : ∀ y ∈ S, f y = 0)
    (hSingular : ∀ y ∈ S, ¬ Surjective ((fderiv ℝ f y).comp vertical))
    {z : P × X} (hz : z ∈ U) (hD : Surjective (fderiv ℝ f z))
    (hDim : finrank ℝ X = finrank ℝ F) :
    ∃ V ∈ 𝓝 z, μ (Prod.fst '' (S ∩ V)) = 0 := by
  let D := fderiv ℝ f z
  obtain ⟨e, he, _, _, hE, hEi, hFst⟩ := exists_smooth_regularFiberChart f hU hz hf hD
  have hDimKer : finrank ℝ P = finrank ℝ D.ker := by
    have h := D.toLinearMap.finrank_range_add_finrank_ker
    have hRank : D.range = ⊤ := LinearMap.range_eq_top.mpr hD
    change finrank ℝ D.range + finrank ℝ D.ker = finrank ℝ (P × X) at h
    rw [hRank, finrank_top, Module.finrank_prod, hDim] at h
    omega
  let J : P ≃L[ℝ] D.ker := (LinearEquiv.ofFinrankEq _ _ hDimKer).toContinuousLinearEquiv
  let H : P →L[ℝ] F × D.ker := (ContinuousLinearMap.inr ℝ F D.ker).comp J.toContinuousLinearMap
  let Q := e.symm ∘ H
  let g := Prod.fst ∘ Q
  let B := {w : P | H w ∈ e.target ∧ Q w ∈ S}
  have hBad (w : P) (hw : w ∈ B) : (fderiv ℝ g w).det = 0 := by
    let y := Q w
    have hy : y ∈ e.source := e.map_target hw.1
    have hEy : e y = H w := e.right_inv hw.1
    have hEAt := (hE.contDiffAt (e.open_source.mem_nhds hy)).differentiableAt (by simp)
    have hEiAt := (hEi.contDiffAt (e.open_target.mem_nhds hw.1)).differentiableAt (by simp)
    have hQDer : HasFDerivAt Q ((fderiv ℝ e.symm (H w)).comp H) w :=
      hEiAt.hasFDerivAt.comp w H.hasFDerivAt
    have hgDer : fderiv ℝ g w = horizontal.comp ((fderiv ℝ e.symm (H w)).comp H) :=
      (horizontal.hasFDerivAt.comp w hQDer).fderiv
    have hProjection : (ContinuousLinearMap.fst ℝ F D.ker).comp (fderiv ℝ e y) = fderiv ℝ f y := by
      have hEq : Prod.fst ∘ e =ᶠ[𝓝 y] f := (e.open_source.eventually_mem hy).mono hFst
      exact ((ContinuousLinearMap.fst ℝ F D.ker).hasFDerivAt.comp y hEAt.hasFDerivAt).fderiv.symm.trans hEq.fderiv_eq
    have hInverse : (fderiv ℝ e.symm (H w)).comp (fderiv ℝ e y) =
        ContinuousLinearMap.id ℝ (P × X) := by
      have hEq : e.symm ∘ e =ᶠ[𝓝 y] (id : P × X → P × X) :=
        (e.open_source.eventually_mem hy).mono (fun q hq => e.left_inv hq)
      have hDc := (((hEy.symm ▸ hEiAt) : DifferentiableAt ℝ e.symm (e y)).hasFDerivAt.comp y
        hEAt.hasFDerivAt).fderiv
      rw [hEq.fderiv_eq, fderiv_id, hEy] at hDc
      exact hDc.symm
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    intro hKer
    have hgi : Injective (fderiv ℝ g w) := LinearMap.ker_eq_bot.mp hKer
    apply hSingular y hw.2
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp
    intro a b hab
    let u := a - b
    have hU₀ : fderiv ℝ f y (0, u) = 0 := by
      change fderiv ℝ f y (0, a) = fderiv ℝ f y (0, b) at hab
      have hu : (0, u) = ((0, a) : P × X) - (0, b) := by ext <;> simp [u]
      rw [hu, map_sub, hab, sub_self]
    let ξ := fderiv ℝ e y (0, u)
    have hξ₀ : ξ.1 = 0 := (congrArg (fun L : (P × X) →L[ℝ] F => L (0, u)) hProjection).trans hU₀
    let v := J.symm ξ.2
    have hv : H v = ξ := Prod.ext hξ₀.symm (J.apply_symm_apply ξ.2)
    have hVert : ((fderiv ℝ e.symm (H w)).comp H) v = (0, u) := by
      rw [ContinuousLinearMap.comp_apply, hv]
      exact congrArg (fun L : (P × X) →L[ℝ] (P × X) => L (0, u)) hInverse
    have hG₀ : fderiv ℝ g w v = 0 := by
      rw [hgDer, ContinuousLinearMap.comp_apply, hVert]
      rfl
    have hv₀ : v = 0 := hgi (hG₀.trans (map_zero _).symm)
    rw [hv₀, map_zero] at hVert
    exact sub_eq_zero.mp (congrArg (Prod.snd : P × X → X) hVert.symm)
  have hMeasure : μ (g '' B) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun w hw => by
        have hq := ((hEi.contDiffAt (e.open_target.mem_nhds hw.1)).comp w H.contDiff.contDiffAt)
        have hDiff : DifferentiableAt ℝ g w :=
          (contDiffAt_fst.comp w hq).differentiableAt (by simp)
        exact hDiff.hasFDerivAt.hasFDerivWithinAt) hBad
  refine ⟨e.source, e.open_source.mem_nhds he, measure_mono_null ?_ hMeasure⟩
  rintro a ⟨y, hy, rfl⟩
  let w := J.symm (e y).2
  have hFy : (e y).1 = 0 := (hFst y hy.2).trans (hZero y hy.1)
  have hW : H w = e y := Prod.ext hFy.symm (J.apply_symm_apply (e y).2)
  have hQ : Q w = y := by
    change e.symm (H w) = y
    rw [hW, e.left_inv hy.2]
  exact ⟨w, ⟨hW.symm ▸ e.map_source hy.2, hQ.symm ▸ hy.1⟩, congrArg Prod.fst hQ⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [BorelSpace P] in
private theorem measure_image_eq_zero_of_local_measure_zero
    {A : Type*} [TopologicalSpace A] [HereditarilyLindelofSpace A]
    (μ : Measure P) {p : A → P} {S : Set A}
    (hLocal : ∀ z ∈ S, ∃ V ∈ 𝓝 z, μ (p '' (S ∩ V)) = 0) :
    μ (p '' S) = 0 := by
  choose V hV hMeasure using hLocal
  obtain ⟨T, hT, hCover⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' V hV
  have hIn : p '' S ⊆ ⋃ z ∈ T, p '' (S ∩ V z z.2) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hCover hz)
    obtain ⟨hyT, hzy⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hyT, ⟨z, ⟨hz, hzy⟩, rfl⟩⟩⟩
  exact measure_mono_null hIn ((measure_biUnion_null_iff hT).mpr fun z _ => hMeasure z z.2)

/-- The critical parameters of an equidimensional smooth family
of equations form a null set when the total differential is
surjective at all the solutions being considered. -/
theorem measure_singular_equidimensional_parameters_eq_zero
    (μ : Measure P) [IsAddHaarMeasure μ] (f : P × X → F)
    {U : Set (P × X)} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {S : Set (P × X)} (hSU : S ⊆ U)
    (hZero : ∀ z ∈ S, f z = 0)
    (hReg : ∀ z ∈ S, Surjective (fderiv ℝ f z))
    (hSingular : ∀ z ∈ S, ¬ Surjective ((fderiv ℝ f z).comp vertical))
    (hDim : finrank ℝ X = finrank ℝ F) :
    μ (Prod.fst '' S) = 0 := by
  exact measure_image_eq_zero_of_local_measure_zero μ (fun z hz =>
    measure_projection_eq_zero_near_regular_fiber_point μ f hU hf hZero hSingular
      (hSU hz) (hReg z hz) hDim)

/-- The null-set conclusion holds when the singular zero
condition is expressed in local auxiliary coordinates near
each bad parameter and point. -/
theorem measure_singular_equidimensional_parameters_of_local_charts
    {A : Type*} [TopologicalSpace A] [SecondCountableTopology A]
    (μ : Measure P) [IsAddHaarMeasure μ] {S : Set (P × A)}
    (hDim : finrank ℝ X = finrank ℝ F)
    (hLocal : ∀ z ∈ S, ∃ (c : A → X) (g : P × X → F) (U : Set (P × X)),
      ContinuousAt c z.2 ∧ IsOpen U ∧ (z.1, c z.2) ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
      Surjective (fderiv ℝ g (z.1, c z.2)) ∧
      ∀ᶠ w in 𝓝 z, w ∈ S → g (w.1, c w.2) = 0 ∧
        ¬ Surjective ((fderiv ℝ g (w.1, c w.2)).comp vertical)) :
    μ (Prod.fst '' S) = 0 := by
  apply measure_image_eq_zero_of_local_measure_zero μ
  intro z hz
  obtain ⟨c, g, U, hc, hU, hzU, hg, hReg, hEv⟩ := hLocal z hz
  let S' : Set (P × X) := {w | g w = 0 ∧ ¬ Surjective ((fderiv ℝ g w).comp vertical)}
  have hZ (w : P × X) (hw : w ∈ S') : g w = 0 := hw.1
  have hSing (w : P × X) (hw : w ∈ S') : ¬ Surjective ((fderiv ℝ g w).comp vertical) := hw.2
  obtain ⟨V, hV, hMeasure⟩ :=
    measure_projection_eq_zero_near_regular_fiber_point μ g hU hg hZ hSing hzU hReg hDim
  let C (w : P × A) := (w.1, c w.2)
  have hC : ContinuousAt C z := continuousAt_fst.prodMk (hc.comp continuousAt_snd)
  have hCV : ∀ᶠ w in 𝓝 z, C w ∈ V := hC hV
  have hNear := hCV.and hEv
  refine ⟨_, hNear, measure_mono_null ?_ hMeasure⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨C w, ⟨hw.2.2 hw.1, hw.2.1⟩, rfl⟩

set_option maxHeartbeats 5900000 in
/-- The local null-set theorem also applies when there are
fewer auxiliary coordinates than equations. Additional
coordinates on which the equations are constant reduce
this case to the equidimensional theorem. -/
theorem measure_singular_parameters_of_local_charts_of_finrank_le
    {A : Type*} [TopologicalSpace A] [SecondCountableTopology A]
    (μ : Measure P) [IsAddHaarMeasure μ] {S : Set (P × A)}
    (hDim : finrank ℝ X ≤ finrank ℝ F)
    (hLocal : ∀ z ∈ S, ∃ (c : A → X) (g : P × X → F) (U : Set (P × X)),
      ContinuousAt c z.2 ∧ IsOpen U ∧ (z.1, c z.2) ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
      Surjective (fderiv ℝ g (z.1, c z.2)) ∧
      ∀ᶠ w in 𝓝 z, w ∈ S → g (w.1, c w.2) = 0 ∧
        ¬ Surjective ((fderiv ℝ g (w.1, c w.2)).comp vertical)) :
    μ (Prod.fst '' S) = 0 := by
  let N := Fin (finrank ℝ F - finrank ℝ X) → ℝ
  have hEqDim : finrank ℝ (X × N) = finrank ℝ F := by
    rw [Module.finrank_prod]
    change finrank ℝ X + finrank ℝ (Fin (finrank ℝ F - finrank ℝ X) → ℝ) = _
    rw [Module.finrank_fin_fun]
    omega
  let L : P × (X × N) →L[ℝ] P × X := (ContinuousLinearMap.fst ℝ P (X × N)).prod
    ((ContinuousLinearMap.fst ℝ X N).comp (ContinuousLinearMap.snd ℝ P (X × N)))
  have hL : Surjective L := fun w => ⟨(w.1, w.2, 0), rfl⟩
  apply measure_singular_equidimensional_parameters_of_local_charts (X := X × N) (F := F) μ hEqDim
  intro z hz
  obtain ⟨c, g, U, hc, hU, hzU, hg, hReg, hEv⟩ := hLocal z hz
  let c' (x : A) := (c x, (0 : N))
  let U' := L ⁻¹' U
  let g' := g ∘ L
  have hD {w : P × (X × N)} (hw : L w ∈ U) :
      fderiv ℝ g' w = (fderiv ℝ g (L w)).comp L := by
    have hgAt := ((hg.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
    exact (hgAt.comp w L.hasFDerivAt).fderiv
  have hAt : L (z.1, c' z.2) ∈ U := hzU
  refine ⟨c', g', U', hc.prodMk continuousAt_const, hU.preimage L.continuous, hAt,
    hg.comp L.contDiff.contDiffOn (fun _ hw => hw), ?_, ?_⟩
  · rw [hD hAt]
    exact hReg.comp hL
  · have hCont : ContinuousAt (fun w : P × A => (w.1, c w.2)) z :=
      continuousAt_fst.prodMk (hc.comp continuousAt_snd)
    have hNear := hCont.eventually (hU.eventually_mem hzU)
    filter_upwards [hNear, hEv] with w hw hCond hwS
    obtain ⟨hZero, hSing⟩ := hCond hwS
    refine ⟨hZero, ?_⟩
    have hAt' : L (w.1, c' w.2) ∈ U := hw
    rw [hD hAt']
    intro hOnto
    apply hSing
    intro v
    obtain ⟨u, hu⟩ := hOnto v
    refine ⟨u.1, ?_⟩
    exact hu

end

end Uniruledness.AbelianCover
