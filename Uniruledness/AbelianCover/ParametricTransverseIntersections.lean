import Uniruledness.AbelianCover.EquidimensionalParameterSard
import Uniruledness.AbelianCover.FiniteTransverseIntersections
import Uniruledness.AbelianCover.SmoothRetractionSubmersion
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! A family with submersive evaluation in its parameter
makes complementary-dimensional intersections transverse
for almost all parameters. -/

namespace Uniruledness.AbelianCover

open Filter Function MeasureTheory MeasureTheory.Measure Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {A D D' F P Q M : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [NormedSpace ℝ D'] [FiniteDimensional ℝ D']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace D P] [IsManifold 𝓘(ℝ, D) ∞ P] [SecondCountableTopology P]
  [TopologicalSpace Q] [ChartedSpace D' Q] [IsManifold 𝓘(ℝ, D') ∞ Q] [SecondCountableTopology Q]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)

set_option maxHeartbeats 8100000 in
/-- The nontransverse parameters have measure zero when the
parameter derivative is surjective at each intersection and
the sum of the source dimensions is at most the target dimension. -/
theorem measure_nontransverse_parameters_of_submersive_at_intersections
    (μ : Measure A) [IsAddHaarMeasure μ]
    (E : A → P → M) {U : Set A} (hU : IsOpen U)
    (hE : ContMDiffOn ((Model A).prod (Model D)) (Model F) ∞ (uncurry E) (U ×ˢ (univ : Set P)))
    (j : Q → M) (hj : ContMDiff (Model D') (Model F) ∞ j)
    (hSub : ∀ a x y, a ∈ U → E a x = j y →
      Surjective (mfderiv (Model A) (Model F) (fun b => E b x) a))
    (hDim : finrank ℝ D + finrank ℝ D' ≤ finrank ℝ F) :
    μ (Prod.fst '' {z : A × (P × Q) | z.1 ∈ U ∧ E z.1 z.2.1 = j z.2.2 ∧
      ¬ IsTransverseIntersectionAt (D := D) (D' := D') (F := F) (E z.1) j z.2.1 z.2.2}) = 0 := by
  let S : Set (A × (P × Q)) := {z | z.1 ∈ U ∧ E z.1 z.2.1 = j z.2.2 ∧
    ¬ IsTransverseIntersectionAt (D := D) (D' := D') (F := F) (E z.1) j z.2.1 z.2.2}
  change μ (Prod.fst '' S) = 0
  apply measure_singular_parameters_of_local_charts_of_finrank_le (X := D × D') (F := F) μ
    (by rw [Module.finrank_prod]; exact hDim)
  rintro ⟨a, x, y⟩ ⟨ha, hMeet, _⟩
  let c₁ := chartAt D x
  let c₂ := chartAt D' y
  let c := chartAt F (E a x)
  let k (z : P × Q) := (c₁ z.1, c₂ z.2)
  let L (w : A × (D × D')) := E w.1 (c₁.symm w.2.1)
  let R (w : A × (D × D')) := j (c₂.symm w.2.2)
  let G (w : A × (D × D')) := c (L w) - c (R w)
  let B := U ×ˢ (c₁.target ×ˢ c₂.target)
  have hx : x ∈ c₁.source := mem_chart_source D x
  have hy : y ∈ c₂.source := mem_chart_source D' y
  have hxInv := c₁.left_inv hx
  have hyInv := c₂.left_inv hy
  have hkc : ContinuousAt k (x, y) := ((c₁.continuousAt hx).comp continuousAt_fst).prodMk
    ((c₂.continuousAt hy).comp continuousAt_snd)
  have hB : IsOpen B := hU.prod (c₁.open_target.prod c₂.open_target)
  have hzB : (a, k (x, y)) ∈ B := ⟨ha, c₁.map_source hx, c₂.map_source hy⟩
  have hci₁ : ContMDiffOn (Model D) (Model D) ∞ c₁.symm c₁.target :=
    contMDiffOn_chart_symm (I := Model D) (x := x)
  have hci₂ : ContMDiffOn (Model D') (Model D') ∞ c₂.symm c₂.target :=
    contMDiffOn_chart_symm (I := Model D') (x := y)
  have hc : ContMDiffOn (Model F) (Model F) ∞ c c.source :=
    contMDiffOn_chart (I := Model F) (x := E a x)
  have hProj₁ : ContMDiff (Model (A × (D × D'))) (Model D) ∞ (fun w : A × (D × D') => w.2.1) :=
    (contDiff_fst.comp contDiff_snd).contMDiff
  have hProj₂ : ContMDiff (Model (A × (D × D'))) (Model D') ∞ (fun w : A × (D × D') => w.2.2) :=
    (contDiff_snd.comp contDiff_snd).contMDiff
  have hPar : ContMDiff (Model (A × (D × D'))) (Model A) ∞ Prod.fst := contDiff_fst.contMDiff
  have hXCoord :=
    hci₁.comp hProj₁.contMDiffOn (show MapsTo (fun w : A × (D × D') => w.2.1) B c₁.target from
      fun _ hw => hw.2.1)
  have hL : ContMDiffOn (Model (A × (D × D'))) (Model F) ∞ L B :=
    hE.comp (hPar.contMDiffOn.prodMk hXCoord) (fun w hw => ⟨hw.1, mem_univ _⟩)
  have hR : ContMDiffOn (Model (A × (D × D'))) (Model F) ∞ R B :=
    hj.comp_contMDiffOn (hci₂.comp hProj₂.contMDiffOn (fun _ hw => hw.2.2))
  let O := B ∩ L ⁻¹' c.source ∩ R ⁻¹' c.source
  have hO : IsOpen O :=
    (hR.mono inter_subset_left).continuousOn.isOpen_inter_preimage
      (hL.continuousOn.isOpen_inter_preimage hB c.open_source) c.open_source
  have hzL : L (a, k (x, y)) = E a x := congrArg (E a) hxInv
  have hzR : R (a, k (x, y)) = j y := congrArg j hyInv
  have hpC : E a x ∈ c.source := mem_chart_source F (E a x)
  have hzCL : L (a, k (x, y)) ∈ c.source := hzL.symm ▸ hpC
  have hzCR : R (a, k (x, y)) ∈ c.source := hzR.symm ▸ hMeet ▸ hpC
  have hzO : (a, k (x, y)) ∈ O := ⟨⟨hzB, hzCL⟩, hzCR⟩
  have hGL : ContMDiffOn (Model (A × (D × D'))) (Model F) ∞ (c ∘ L) O :=
    hc.comp (hL.mono (inter_subset_left.trans inter_subset_left)) (fun _ hw => hw.1.2)
  have hGR : ContMDiffOn (Model (A × (D × D'))) (Model F) ∞ (c ∘ R) O :=
    hc.comp (hR.mono (inter_subset_left.trans inter_subset_left)) (fun _ hw => hw.2)
  have hG : ContDiffOn ℝ ∞ G O := (hGL.sub hGR).contDiffOn
  have hTAt : ContMDiffAt (Model A) (Model F) ∞ (fun b => E b x) a :=
    (hE.contMDiffAt ((hU.prod isOpen_univ).mem_nhds
      (show (a, x) ∈ U ×ˢ univ from ⟨ha, mem_univ _⟩))).comp a
      ((contMDiff_id.prodMk contMDiff_const) a)
  have hCS : E a x ∈ (extChartAt (Model F) (E a x)).source := mem_extChartAt_source _
  have hDerivative : Surjective (fderiv ℝ (c ∘ fun b => E b x) a) := by
    have hCAt := (hc.contMDiffAt (c.open_source.mem_nhds hpC)).mdifferentiableAt (by simp)
    have hDiff := hTAt.mdifferentiableAt (by simp)
    have hEq : fderiv ℝ (c ∘ fun b => E b x) a =
        (mvfderiv (Model F) c (E a x)).comp (mfderiv (Model A) (Model F) (fun b => E b x) a) := by
      ext v
      have h := mvfderiv_comp_apply a hCAt hDiff (show TangentSpace (Model A) a from v)
      rw [mvfderiv_eq_fderiv] at h
      exact h
    rw [hEq]
    have hOnto : Surjective (mvfderiv (Model F) c (E a x)) :=
      (isInvertible_mfderiv_extChartAt hCS).surjective
    exact hOnto.comp (hSub a x y ha hMeet)
  have hTotal : Surjective (fderiv ℝ G (a, k (x, y))) := by
    let w := k (x, y)
    have hLin : HasFDerivAt (fun u : A => (u, w)) (ContinuousLinearMap.inl ℝ A (D × D')) a :=
      ((hasFDerivAt_id (𝕜 := ℝ) a).prodMk (hasFDerivAt_const w a)).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    have hDiff := ((hG.contDiffAt (hO.mem_nhds hzO)).differentiableAt (by simp)).hasFDerivAt
    have hComp := (hDiff.comp a hLin).fderiv
    have hEq : G ∘ (fun u : A => (u, w)) = fun u => c (E u x) - c (j y) := by
      funext b
      change c (E b (c₁.symm (c₁ x))) - c (j (c₂.symm (c₂ y))) = _
      rw [hxInv, hyInv]
    rw [hEq, fderiv_sub_const] at hComp
    exact fun v => by
      obtain ⟨u, hu⟩ := hDerivative v
      exact ⟨(ContinuousLinearMap.inl ℝ A (D × D')) u,
        (congrArg (fun D₀ : A →L[ℝ] F => D₀ u) hComp).symm.trans hu⟩
  refine ⟨k, G, O, hkc, hO, hzO, hG, hTotal, ?_⟩
  have hSnd : ContinuousAt (Prod.snd : A × (P × Q) → P × Q) (a, x, y) := continuousAt_snd
  have hCs : ContinuousAt (fun z : A × (P × Q) => k z.2) (a, x, y) := hkc.comp_of_eq hSnd rfl
  have hC : ContinuousAt (fun z : A × (P × Q) => (z.1, k z.2)) (a, x, y) :=
    continuousAt_fst.prodMk hCs
  have hNear : ∀ᶠ z in 𝓝 (a, x, y), (z.1, k z.2) ∈ O := hC (hO.mem_nhds hzO)
  have hX := (continuous_snd.fst.continuousAt (x := (a, x, y))).eventually (c₁.open_source.eventually_mem hx)
  have hY := (continuous_snd.snd.continuousAt (x := (a, x, y))).eventually (c₂.open_source.eventually_mem hy)
  filter_upwards [hNear, hX, hY] with z hz hx' hy' hzS
  have hz' : (z.1, k z.2) ∈ O := hz
  have hL' : L (z.1, k z.2) = E z.1 z.2.1 := congrArg (E z.1) (c₁.left_inv hx')
  have hR' : R (z.1, k z.2) = j z.2.2 := congrArg j (c₂.left_inv hy')
  refine ⟨?_, ?_⟩
  · change c (L (z.1, k z.2)) - c (R (z.1, k z.2)) = 0
    rw [hL', hR', hzS.2.1, sub_self]
  · intro hOnto
    apply hzS.2.2
    have hLc : L (z.1, k z.2) ∈ c.source := hz'.1.2
    have hRc : R (z.1, k z.2) ∈ c.source := hz'.2
    refine ⟨c₁, c₂, c, hx', hy', hL' ▸ hLc, hR' ▸ hRc, hci₁, hci₂, hc,
      contMDiffOn_chart_symm (I := Model F) (x := E a x), ?_⟩
    let w := k z.2
    have hLin : HasFDerivAt (fun u : D × D' => (z.1, u))
        (ContinuousLinearMap.inr ℝ A (D × D')) w :=
      ((hasFDerivAt_const z.1 w).prodMk (hasFDerivAt_id (𝕜 := ℝ) w)).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    have hDiff := ((hG.contDiffAt (hO.mem_nhds hz')).differentiableAt (by simp)).hasFDerivAt
    have hEq := (hDiff.comp w hLin).fderiv
    change Surjective (fderiv ℝ (G ∘ fun u : D × D' => (z.1, u)) w)
    rw [hEq]
    exact hOnto


/-- If the sum of the source dimensions is strictly smaller
than the target dimension, almost every parameter avoids all
intersections. -/
theorem measure_intersection_parameters_eq_zero_of_finrank_lt
    (μ : Measure A) [IsAddHaarMeasure μ]
    (E : A → P → M) {U : Set A} (hU : IsOpen U)
    (hE : ContMDiffOn ((Model A).prod (Model D)) (Model F) ∞ (uncurry E) (U ×ˢ (univ : Set P)))
    (j : Q → M) (hj : ContMDiff (Model D') (Model F) ∞ j)
    (hSub : ∀ a x y, a ∈ U → E a x = j y →
      Surjective (mfderiv (Model A) (Model F) (fun b => E b x) a))
    (hDim : finrank ℝ D + finrank ℝ D' < finrank ℝ F) :
    μ {a ∈ U | ∃ x y, E a x = j y} = 0 := by
  apply measure_mono_null _ (measure_nontransverse_parameters_of_submersive_at_intersections
    μ E hU hE j hj hSub hDim.le)
  rintro a ⟨ha, x, y, heq⟩
  exact ⟨(a, x, y), ⟨ha, heq, fun h => hDim.not_ge h.finrank_le⟩, rfl⟩

/-- The nontransverse parameters have measure zero when the
parameter variation of the first map covers all target
directions and the sum of the source dimensions is at most
the target dimension. -/
theorem measure_nontransverse_intersection_parameters_eq_zero_of_finrank_le
    (μ : Measure A) [IsAddHaarMeasure μ]
    (T : M × A → M) {U : Set A} (hU : IsOpen U)
    (hT : ContMDiffOn ((Model F).prod (Model A)) (Model F) ∞ T ((univ : Set M) ×ˢ U))
    (hSub : ∀ x a, a ∈ U → Surjective (mfderiv (Model A) (Model F) (fun b => T (x, b)) a))
    (e : P → M) (j : Q → M)
    (he : ContMDiff (Model D) (Model F) ∞ e) (hj : ContMDiff (Model D') (Model F) ∞ j)
    (hDim : finrank ℝ D + finrank ℝ D' ≤ finrank ℝ F) :
    let E (a : A) (x : P) := T (e x, a)
    μ (Prod.fst '' {z : A × (P × Q) | z.1 ∈ U ∧ E z.1 z.2.1 = j z.2.2 ∧
      ¬ IsTransverseIntersectionAt (D := D) (D' := D') (F := F) (E z.1) j z.2.1 z.2.2}) = 0 := by
  let E (a : A) (x : P) := T (e x, a)
  have hE : ContMDiffOn ((Model A).prod (Model D)) (Model F) ∞ (uncurry E) (U ×ˢ univ) :=
    hT.comp ((he.comp contMDiff_snd).prodMk contMDiff_fst).contMDiffOn
      (fun z hz => ⟨mem_univ _, hz.1⟩)
  exact measure_nontransverse_parameters_of_submersive_at_intersections μ E hU hE j hj
    (fun a x _ ha _ => hSub (e x) a ha) hDim

/-- The nontransverse parameters have measure zero when the
parameter variation of the first map covers all target
directions and the two source dimensions sum to the target
dimension. -/
theorem measure_nontransverse_intersection_parameters_eq_zero
    (μ : Measure A) [IsAddHaarMeasure μ]
    (T : M × A → M) {U : Set A} (hU : IsOpen U)
    (hT : ContMDiffOn ((Model F).prod (Model A)) (Model F) ∞ T ((univ : Set M) ×ˢ U))
    (hSub : ∀ x a, a ∈ U → Surjective (mfderiv (Model A) (Model F) (fun b => T (x, b)) a))
    (e : P → M) (j : Q → M)
    (he : ContMDiff (Model D) (Model F) ∞ e) (hj : ContMDiff (Model D') (Model F) ∞ j)
    (hDim : finrank ℝ D + finrank ℝ D' = finrank ℝ F) :
    let E (a : A) (x : P) := T (e x, a)
    μ (Prod.fst '' {z : A × (P × Q) | z.1 ∈ U ∧ E z.1 z.2.1 = j z.2.2 ∧
      ¬ IsTransverseIntersectionAt (D := D) (D' := D') (F := F) (E z.1) j z.2.1 z.2.2}) = 0 :=
  measure_nontransverse_intersection_parameters_eq_zero_of_finrank_le μ T hU hT hSub e j he hj hDim.le

end

end Uniruledness.AbelianCover
