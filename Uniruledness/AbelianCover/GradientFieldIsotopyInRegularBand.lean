import Uniruledness.AbelianCover.StationaryLevelIsotopy
import Uniruledness.AbelianCover.RegularHeightChartFlowLift

/-! A stationary level isotopy changes a gradient-like
transport inside a regular band while preserving the height
slope and the field outside its support interval. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D E N M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace D N] [IsManifold 𝓘(ℝ, D) ∞ N]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ
private abbrev ProductModel (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := (Model D).prod R

omit [IsManifold 𝓘(ℝ, D) ∞ N] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem mfderiv_secondUnit_of_stationary_product_map
    (H : N × ℝ → N × ℝ) (hH : ContMDiff (ProductModel D) (ProductModel D) ∞ H)
    (g : N → N) {J : Set ℝ} (hJ : IsOpen J)
    (hEq : ∀ x : N, ∀ t ∈ J, H (x, t) = (g x, t))
    (z : N × ℝ) (hz : z.2 ∈ J) :
    mfderiv (ProductModel D) (ProductModel D) H z (0, 1) = ((0 : D), (1 : ℝ)) := by
  have hPath (x : N) : HasMFDerivAt R (ProductModel D) (fun t : ℝ => (x, t)) z.2
      (ContinuousLinearMap.inr ℝ D ℝ) := by
    have hc : HasMFDerivAt R (Model D) (fun _ : ℝ => x) z.2 0 := hasMFDerivAt_const _ _
    have hi : HasMFDerivAt R R (id : ℝ → ℝ) z.2 (ContinuousLinearMap.id ℝ ℝ) := hasMFDerivAt_id _
    exact (hc.prodMk hi).congr_mfderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hLeft := ((hH z).mdifferentiableAt (by simp)).hasMFDerivAt.comp z.2 (hPath z.1)
  have he : (H ∘ fun t : ℝ => (z.1, t)) =ᶠ[𝓝 z.2] (fun t => (g z.1, t)) :=
    (hJ.eventually_mem hz).mono fun t ht => hEq z.1 t ht
  have hEval := hLeft.mfderiv
  rw [he.mfderiv_eq, (hPath (g z.1)).mfderiv] at hEval
  exact (congrArg (fun L : ℝ →L[ℝ] (D × ℝ) => L 1) hEval).symm

set_option maxHeartbeats 6000000 in
/-- Insert a stationary level isotopy in an orbit chart. The
resulting field follows the changed chart inside the regular
band, agrees with the original field off the isotopy interval,
and has exactly the original height derivative everywhere. -/
theorem exists_gradientField_isotopy_in_regular_band
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f)
    (W : ∀ x : M, TangentSpace (Model E) x)
    (hW : ContMDiff (Model E) ((Model E).prod (Model E)) ∞
      (fun x => TotalSpace.mk' E x (W x)))
    (C : OpenPartialHomeomorph (N × ℝ) M)
    (hC : ContMDiffOn (ProductModel D) (Model E) ∞ C C.source)
    (hCi : ContMDiffOn (Model E) (ProductModel D) ∞ C.symm C.target)
    {l u a b : ℝ} (hla : l < a) (hbu : b < u)
    (hCS : C.source = (univ : Set N) ×ˢ Ioo l u) (hCT : C.target = f ⁻¹' Ioo l u)
    (hHeight : ∀ z ∈ C.source, f (C z) = z.2)
    (hNormalize : ∀ x ∈ C.target,
      let slope : ℝ := mfderiv (Model E) R f x (W x)
      0 < slope ∧ slope • regularHeightChartLift (D := D) (E := E) C x = W x)
    (H : OpenPartialHomeomorph (N × ℝ) (N × ℝ))
    (hHS : H.source = univ) (hHT : H.target = univ)
    (hH : ContMDiff (ProductModel D) (ProductModel D) ∞ H)
    (hHi : ContMDiff (ProductModel D) (ProductModel D) ∞ H.symm)
    (hTime : ∀ z, (H z).2 = z.2)
    (g₀ g₁ : N → N)
    (h₀ : ∀ (x : N) (t : ℝ), t ≤ a → H (x, t) = (g₀ x, t))
    (h₁ : ∀ (x : N) (t : ℝ), b ≤ t → H (x, t) = (g₁ x, t)) :
    let T := H.trans C
    let slope (x : M) : ℝ := mfderiv (Model E) R f x (W x)
    ∃ V : ∀ x : M, TangentSpace (Model E) x,
      T.source = C.source ∧ T.target = C.target ∧
      ContMDiffOn (ProductModel D) (Model E) ∞ T T.source ∧
      ContMDiffOn (Model E) (ProductModel D) ∞ T.symm T.target ∧
      (∀ z ∈ T.source, f (T z) = z.2) ∧
      ContMDiff (Model E) ((Model E).prod (Model E)) ∞ (fun x => TotalSpace.mk' E x (V x)) ∧
      (∀ x, mfderiv (Model E) R f x (V x) = mfderiv (Model E) R f x (W x)) ∧
      (∀ x, f x ∉ Icc a b → V x = W x) ∧
      (∀ x, W x = 0 → V x = 0) ∧
      ∀ x ∈ T.target, V x = slope x • regularHeightChartLift (D := D) (E := E) T x := by
  classical
  dsimp only
  let T := H.trans C
  let slope (x : M) : ℝ := mfderiv (Model E) R f x (W x)
  have hTS : T.source = C.source := by
    ext z
    rw [show T.source = H.source ∩ H ⁻¹' C.source from OpenPartialHomeomorph.trans_source H C]
    rw [hHS, univ_inter, hCS]
    change ((H z).1 ∈ univ ∧ (H z).2 ∈ Ioo l u) ↔ z.1 ∈ univ ∧ z.2 ∈ Ioo l u
    rw [hTime]
    simp
  have hTT : T.target = C.target := by
    change (C.symm.trans H.symm).source = C.target
    rw [OpenPartialHomeomorph.trans_source]
    change C.target ∩ C.symm ⁻¹' H.target = C.target
    rw [hHT, preimage_univ, inter_univ]
  have hT : ContMDiffOn (ProductModel D) (Model E) ∞ T T.source :=
    hC.comp hH.contMDiffOn inter_subset_right
  have hTi : ContMDiffOn (Model E) (ProductModel D) ∞ T.symm T.target := by
    rw [hTT]
    exact hHi.comp_contMDiffOn hCi
  have hTHeight (z : N × ℝ) (hz : z ∈ T.source) : f (T z) = z.2 :=
    (hHeight (H z) hz.2).trans (hTime z)
  let O := (f ⁻¹' Icc a b)ᶜ
  have hO : IsOpen O := (isClosed_Icc.preimage hf.continuous).isOpen_compl
  have hCover : T.target ∪ O = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : f x ∈ Icc a b
    · apply Or.inl
      rw [hTT, hCT]
      exact ⟨hla.trans_le hx.1, hx.2.trans_lt hbu⟩
    · exact Or.inr hx
  let V (x : M) : TangentSpace (Model E) x :=
    if x ∈ T.target then slope x • regularHeightChartLift (D := D) (E := E) T x else W x
  have hVIn (x : M) (hx : x ∈ T.target) :
      V x = slope x • regularHeightChartLift (D := D) (E := E) T x := ite_eq_left hx
  have hVOut (x : M) (hx : x ∉ T.target) : V x = W x := ite_eq_right hx
  have hAgree (x : M) (hx : x ∈ O) : V x = W x := by
    by_cases hxt : x ∈ T.target
    · let z := T.symm x
      have hz : z ∈ T.source := T.map_target hxt
      have hzC : H z ∈ C.source := hz.2
      have hBack : C (H z) = x := T.right_inv hxt
      have hfz : f x = z.2 := (congrArg f hBack).symm.trans (hTHeight z hz)
      have hVert : mfderiv (ProductModel D) (ProductModel D) H z (0, 1) = ((0 : D), (1 : ℝ)) := by
        by_cases hl : z.2 < a
        · exact mfderiv_secondUnit_of_stationary_product_map H hH g₀ isOpen_Iio
            (fun p t ht => h₀ p t ht.le) z hl
        · have hu : b < z.2 := by
            by_contra! h
            apply hx
            change f x ∈ Icc a b
            rw [hfz]
            exact ⟨le_of_not_gt hl, h⟩
          exact mfderiv_secondUnit_of_stationary_product_map H hH g₁ isOpen_Ioi
            (fun p t ht => h₁ p t ht.le) z hu
      have hD := mfderiv_comp z ((hC.contMDiffAt (C.open_source.mem_nhds hzC)).mdifferentiableAt (by simp))
        ((hH z).mdifferentiableAt (by simp))
      have hLift : regularHeightChartLift (D := D) (E := E) T x =
          regularHeightChartLift (D := D) (E := E) C x := by
        have h := congrArg (fun L : (D × ℝ) →L[ℝ] E => L (0, 1)) hD
        change regularHeightChartLift (D := D) (E := E) T x =
          mfderiv (ProductModel D) (Model E) C (H z)
            (mfderiv (ProductModel D) (ProductModel D) H z (0, 1)) at h
        rw [hVert, ← C.left_inv hzC, hBack] at h
        exact h
      rw [hVIn x hxt, hLift]
      exact (hNormalize x (hTT ▸ hxt)).2
    · exact hVOut x hxt
  have hVOn : ContMDiffOn (Model E) ((Model E).prod (Model E)) ∞
      (fun x => TotalSpace.mk' E x (V x)) T.target :=
    ((contMDiff_heightSlope_of_smooth_field f hf W hW).contMDiffOn.smul_section
      (contMDiffOn_regularHeightChartLift T hT hTi)).congr
        (fun x hx => congrArg (TotalSpace.mk' E x) (hVIn x hx))
  have hVOff : ContMDiffOn (Model E) ((Model E).prod (Model E)) ∞
      (fun x => TotalSpace.mk' E x (V x)) O :=
    hW.contMDiffOn.congr (fun x hx => congrArg (TotalSpace.mk' E x) (hAgree x hx))
  have hV : ContMDiff (Model E) ((Model E).prod (Model E)) ∞ (fun x => TotalSpace.mk' E x (V x)) :=
    contMDiffOn_univ.mp (hCover ▸ hVOn.union_of_isOpen hVOff T.open_target hO)
  refine ⟨V, hTS, hTT, hT, hTi, hTHeight, hV, ?_, hAgree, ?_, hVIn⟩
  · intro x
    by_cases hx : x ∈ T.target
    · rw [hVIn x hx, map_smul, mfderiv_regularHeightChartLift_eq_one f hf T hT hTHeight hx]
      change slope x * 1 = slope x
      exact mul_one _
    · rw [hVOut x hx]
  · intro x hx
    by_cases ht : x ∈ T.target
    · have hs : slope x = 0 := by dsimp [slope]; rw [hx, map_zero]; rfl
      rw [hVIn x ht, hs, zero_smul]
    · exact (hVOut x ht).trans hx

end

end Uniruledness.AbelianCover
