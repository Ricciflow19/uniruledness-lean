import Uniruledness.AbelianCover.MorseChartCutoffPerturbation
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! A smooth family preserves regularity on a compact subset for
all sufficiently close parameter values. -/

namespace Uniruledness.AbelianCover

open Filter Function Set
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev R := 𝓘(ℝ, ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- In a fixed chart the vanishing of the coordinate derivative
is equivalent to vanishing of the manifold derivative. -/
theorem fderiv_smooth_openChart_eq_zero_iff_mfderiv_eq_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) R ∞ f) (c : OpenPartialHomeomorph M F)
    (hcOn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ c c.source)
    (hciOn : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ c.symm c.target) {x : M} (hx : x ∈ c.source) :
    fderiv ℝ (f ∘ c.symm) (c x) = 0 ↔
      mfderiv 𝓘(ℝ, E) R f x = 0 := by
  let g := f ∘ c.symm
  have hc := hcOn.contMDiffAt (c.open_source.mem_nhds hx)
  have hci := hciOn.contMDiffAt
    (c.open_target.mem_nhds (c.map_source hx))
  have hg := hf.contMDiffAt.comp (c x) hci
  have hFM : fderiv ℝ g (c x) = mfderiv 𝓘(ℝ, F) R g (c x) :=
    (mfderiv_eq_fderiv (f := g) (x := c x)).symm
  constructor
  · intro h
    have hId : f =ᶠ[𝓝 x] g ∘ c := (c.open_source.eventually_mem hx).mono fun y hy =>
      (congrArg f (c.left_inv hy)).symm
    have hG₀ : mfderiv 𝓘(ℝ, F) R g (c x) = 0 := hFM.symm.trans h
    have hComp := mfderiv_comp x (hg.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ, E) R (g ∘ c) x = (mfderiv 𝓘(ℝ, F) R g (c x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) c x) at hComp
    have hZero : mfderiv 𝓘(ℝ, E) R (g ∘ c) x = 0 := hComp.trans (by rw [hG₀, ContinuousLinearMap.zero_comp])
    rw [hId.mfderiv_eq, hZero, ContinuousLinearMap.comp_zero]
  · intro h
    have hL := mfderiv_comp (c x) (hf.contMDiffAt.mdifferentiableAt (by simp)) (hci.mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ, F) R g (c x) =
      (mfderiv 𝓘(ℝ, E) R f (c.symm (c x)) : E →L[ℝ] ℝ).comp
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) c.symm (c x) : F →L[ℝ] E) at hL
    have hZero : mfderiv 𝓘(ℝ, E) R f (c.symm (c x)) = 0 := by rwa [c.left_inv hx]
    rw [hZero, ContinuousLinearMap.zero_comp] at hL
    exact hFM.trans hL

/-- The preferred chart detects the vanishing of the derivative. -/
theorem fderiv_chart_eq_zero_iff_mfderiv_eq_zero
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) R ∞ f) {p x : M} (hx : x ∈ (chartAt E p).source) :
    fderiv ℝ (f ∘ (chartAt E p).symm) (chartAt E p x) = 0 ↔
      mfderiv 𝓘(ℝ, E) R f x = 0 :=
  fderiv_smooth_openChart_eq_zero_iff_mfderiv_eq_zero hf (chartAt E p)
    contMDiffOn_chart contMDiffOn_chart_symm hx

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Joint smoothness of a parameterized height implies that its
regular points form an open set in parameter times manifold. -/
theorem isOpen_parameterized_mfderiv_ne_zero
    {F : P → M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, E)) R ∞ (uncurry F)) :
    IsOpen {z : P × M | mfderiv 𝓘(ℝ, E) R (F z.1) z.2 ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  let c := chartAt E z.2
  have hSource : z.2 ∈ c.source := mem_chart_source _ _
  let b (a : P) (y : E) := F a (c.symm y)
  have hPre : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, P).prod 𝓘(ℝ, E)) ∞
      (fun s : P × E => (s.1, c.symm s.2)) (univ ×ˢ c.target) :=
    contMDiff_fst.contMDiffOn.prodMk
      (contMDiffOn_chart_symm.comp contMDiff_snd.contMDiffOn (fun _ h => h.2))
  have hProd := hF.comp_contMDiffOn hPre
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hProd
  have hB : ContDiffOn ℝ 1 (uncurry b) (univ ×ˢ c.target) :=
    (contMDiffOn_iff_contDiffOn.mp hProd).of_le (by simp)
  have hSmooth (a : P) : ContMDiff 𝓘(ℝ, E) R ∞ (F a) :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hB₀ : fderiv ℝ (b z.1) (c z.2) ≠ 0 := fun h =>
    hz ((fderiv_chart_eq_zero_iff_mfderiv_eq_zero (hSmooth z.1) hSource).mp h)
  have hAt : ContinuousAt (fun q : P × E => fderiv ℝ (b q.1) q.2) (z.1, c z.2) :=
    (hB.fderiv_right (n := 0) c.open_target).continuousOn.continuousAt
      ((isOpen_univ.prod c.open_target).mem_nhds ⟨mem_univ _, c.map_source hSource⟩)
  have hMap : ContinuousAt (fun q : P × M => (q.1, c q.2)) z :=
    continuous_fst.continuousAt.prodMk
      ((c.continuousOn.continuousAt (c.open_source.mem_nhds hSource)).comp continuous_snd.continuousAt)
  have hAt' : ContinuousAt (fun q : P × M => fderiv ℝ (b q.1) (c q.2)) z :=
    hAt.comp' (f := fun q : P × M => (q.1, c q.2))
      (g := fun q : P × E => fderiv ℝ (b q.1) q.2) hMap
  filter_upwards [hAt'.eventually_ne hB₀,
    continuous_snd.continuousAt (c.open_source.mem_nhds hSource)] with q hq hq'
  exact fun h => hq ((fderiv_chart_eq_zero_iff_mfderiv_eq_zero (hSmooth q.1) hq').mpr h)

/-- The regular points of one parameterized height on a compact
subset stay regular as the parameter varies in a neighborhood. -/
theorem eventually_mfderiv_ne_zero_on_compact_parameter_family
    {F : P → M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, E)) R ∞ (uncurry F))
    {K : Set M} (hK : IsCompact K) {a : P}
    (hReg : ∀ x ∈ K, mfderiv 𝓘(ℝ, E) R (F a) x ≠ 0) :
    ∀ᶠ b in 𝓝 a, ∀ x ∈ K, mfderiv 𝓘(ℝ, E) R (F b) x ≠ 0 := by
  obtain ⟨U, W, hU, _, ha, hKW, hSubset⟩ := generalized_tube_lemma isCompact_singleton hK
    (isOpen_parameterized_mfderiv_ne_zero hF) (by
      rintro ⟨b, x⟩ ⟨hb, hx⟩
      have hba : b = a := hb
      subst b
      exact hReg x hx)
  filter_upwards [hU.mem_nhds (ha rfl)] with b hb x hx
  exact hSubset (show (b, x) ∈ U ×ˢ W from ⟨hb, hKW hx⟩)

end

end Uniruledness.AbelianCover
