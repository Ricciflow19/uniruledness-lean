import Uniruledness.AbelianCover.HermitianLineCurvature
import Uniruledness.AbelianCover.HolomorphicAtlasDeRhamTwo

/-!
# The real curvature class of a holomorphic line cocycle
-/

namespace Uniruledness.AbelianCover

open Filter Set ContinuousAlternatingMap
open scoped ContDiff Topology

noncomputable section

variable {M E I : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- Smooth positive weights for a Hermitian metric in local frames
of a holomorphic line. -/
structure ChartHermitianLineMetric (c : I → OpenPartialHomeomorph M E) (g : I → I → E → ℂ) where
  density : I → E → ℝ
  smooth : ∀ i, ContDiffOn ℝ ∞ (density i) (c i).target
  positive : ∀ i x, x ∈ (c i).target → 0 < density i x
  transition : ∀ i j x, x ∈ (c i).source → x ∈ (c j).source →
    density i (c i x) = density j (c j x) * Complex.normSq (g i j (c i x))

private theorem complexPotentialOneForm_smooth {f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (complexPotentialOneForm f) U := by
  let L := (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv
  have hCov : ContDiffOn ℝ ∞ (complexPotentialCovector f) U :=
    complexPotentialCovector_contDiffOn_of_succ hU (by simpa using hf)
  exact L.contDiff.comp_contDiffOn hCov

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem lineMetric_log_smooth {c : I → OpenPartialHomeomorph M E} {g : I → I → E → ℂ}
    (m : ChartHermitianLineMetric c g) (i : I) :
    ContDiffOn ℝ ∞ (fun x => Real.log (m.density i x)) (c i).target :=
  (m.smooth i).log (fun x hx => (m.positive i x hx).ne')

variable [CompleteSpace E]

variable (c : I → OpenPartialHomeomorph M E) (A : I → I → E → E →L[ℂ] E) (g : I → I → E → ℂ)
  (hT : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ ((c i).symm.trans (c j)) x)
  (hA : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, HasFDerivAt ((c i).symm.trans (c j)) (A i j x) x)
  (hg : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ (g i j) x)
  (hg₀ : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, g i j x ≠ 0)

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The curvature of local Hermitian densities gives a smooth closed
real two-form on the atlas. -/
def chartHermitianLineMetricCurvature (m : ChartHermitianLineMetric c g) : closedChartTwoForms c A := by
  refine ⟨fun i => hermitianLineCurvature (m.density i), ⟨?_, ?_⟩⟩
  · refine ⟨fun i => contDiffOn_extDeriv_smooth (c i).open_target
      (complexPotentialOneForm_smooth (c i).open_target (lineMetric_log_smooth m i)), ?_⟩
    intro i j x hx
    let T := (c i).symm.trans (c j)
    have hx' : T x ∈ (c j).target := (T.map_source hx).1
    have hFrame : m.density i =ᶠ[𝓝 x] fun y => m.density j (T y) * Complex.normSq (g i j y) := by
      filter_upwards [T.open_source.eventually_mem hx] with y hy
      have hy' : y ∈ (c i).target ∧ (c i).symm y ∈ (c j).source := hy
      have h := m.transition i j ((c i).symm y) ((c i).map_target hy'.1) hy'.2
      rwa [(c i).right_inv hy'.1] at h
    have hM := ((m.smooth j).contDiffAt ((c j).open_target.mem_nhds hx')).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
    have h := hermitianLineCurvature_pullback (hT i j x hx) hM (m.positive j (T x) hx')
      (hg i j x hx) (hg₀ i j x hx) hFrame
    rwa [(hA i j x hx).restrictScalars ℝ |>.fderiv] at h
  · intro i x hx
    exact extDeriv_complexPotentialCurvature_eq_zero
      (((lineMetric_log_smooth m i).contDiffAt ((c i).open_target.mem_nhds hx)).of_le (by simp))

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Any two Hermitian metrics for the same local line transitions have
equal real curvature classes. The logarithm of their ratio gives a
globally compatible primitive for the curvature difference. -/
theorem chartHermitianLineMetric_curvatureClass_eq (m n : ChartHermitianLineMetric c g) :
    (Submodule.Quotient.mk (chartHermitianLineMetricCurvature c A g hT hA hg hg₀ m) : AtlasDeRhamTwo c A) =
      Submodule.Quotient.mk (chartHermitianLineMetricCurvature c A g hT hA hg hg₀ n) := by
  rw [atlasDeRhamTwo_classes_eq_iff]
  let f (i : I) (x : E) := Real.log (m.density i x) - Real.log (n.density i x)
  have hf (i : I) : ContDiffOn ℝ ∞ (f i) (c i).target :=
    (lineMetric_log_smooth m i).sub (lineMetric_log_smooth n i)
  let θ : smoothCompatibleChartForms c A 1 := ⟨fun i => complexPotentialOneForm (f i), by
    refine ⟨fun i => complexPotentialOneForm_smooth (c i).open_target (hf i), ?_⟩
    intro i j x hx
    let T := (c i).symm.trans (c j)
    have hNear : f i =ᶠ[𝓝 x] f j ∘ T := by
      filter_upwards [T.open_source.eventually_mem hx] with y hy
      have hy' : y ∈ (c i).target ∧ (c i).symm y ∈ (c j).source := hy
      have hy'' : T y ∈ (c j).target := (T.map_source hy).1
      have hNorm := (Complex.normSq_pos.mpr (hg₀ i j y hy)).ne'
      have hLog (r : ChartHermitianLineMetric c g) : Real.log (r.density i y) =
          Real.log (r.density j (T y)) + Real.log (Complex.normSq (g i j y)) := by
        have hr := r.transition i j ((c i).symm y) ((c i).map_target hy'.1) hy'.2
        rw [(c i).right_inv hy'.1] at hr
        change r.density i y = r.density j (T y) * Complex.normSq (g i j y) at hr
        rw [hr, Real.log_mul (r.positive j (T y) hy'').ne' hNorm]
      change Real.log (m.density i y) - Real.log (n.density i y) =
        Real.log (m.density j (T y)) - Real.log (n.density j (T y))
      rw [hLog m, hLog n]
      ring
    have hx' : T x ∈ (c j).target := (T.map_source hx).1
    have hDiff := ((hf j).contDiffAt ((c j).open_target.mem_nhds hx')).differentiableAt (by simp)
    have hEq : complexPotentialOneForm (f i) x = complexPotentialOneForm (f j ∘ T) x :=
      congrArg (ofSubsingleton ℝ E ℝ (0 : Fin 1)) (complexPotentialCovector_congr hNear)
    have hp := complexPotentialOneForm_comp_of_holomorphic hDiff (hT i j x hx).differentiableAt
    rw [(hA i j x hx).restrictScalars ℝ |>.fderiv] at hp
    exact hEq.trans hp⟩
  refine ⟨θ, fun i x hx => ?_⟩
  change hermitianLineCurvature (m.density i) x - hermitianLineCurvature (n.density i) x =
    extDeriv (complexPotentialOneForm (f i)) x
  have hU := (c i).open_target.mem_nhds hx
  have hm := ((lineMetric_log_smooth m i).contDiffAt hU).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have hn := ((lineMetric_log_smooth n i).contDiffAt hU).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have hF : f i = fun y => Real.log (m.density i y) + (-1 : ℝ) * Real.log (n.density i y) := by
    funext y
    simp [f, sub_eq_add_neg]
  unfold hermitianLineCurvature
  rw [hF, extDeriv_complexPotentialOneForm_add hm (contDiffAt_const.mul hn),
    extDeriv_complexPotentialOneForm_const_mul (-1) hn, neg_one_smul, sub_eq_add_neg]


/-- The complex differential of a global smooth potential is a
compatible real one-form in every holomorphic chart. -/
def globalComplexPotentialOneForm (f : M → ℝ)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f ∘ (c i).symm) (c i).target) :
    smoothCompatibleChartForms c A 1 := by
  refine ⟨fun i => complexPotentialOneForm (f ∘ (c i).symm),
    ⟨fun i => complexPotentialOneForm_smooth (c i).open_target (hf i), ?_⟩⟩
  intro i j x hx
  let T := (c i).symm.trans (c j)
  have hNear : f ∘ (c i).symm =ᶠ[𝓝 x] (f ∘ (c j).symm) ∘ T := by
    filter_upwards [T.open_source.eventually_mem hx] with y hy
    exact (congrArg f ((c j).left_inv hy.2)).symm
  have hDiff := ((hf j).contDiffAt ((c j).open_target.mem_nhds (T.map_source hx).1)).differentiableAt
    (by simp)
  have hComp := complexPotentialOneForm_comp_of_holomorphic hDiff (hT i j x hx).differentiableAt
  rw [(hA i j x hx).restrictScalars ℝ |>.fderiv] at hComp
  exact (congrArg (ofSubsingleton ℝ E ℝ (0 : Fin 1)) (complexPotentialCovector_congr hNear)).trans hComp

include hT hA in
/-- A difference that is the complex curvature of one global potential
represents zero in real degree-two de Rham cohomology. -/
theorem atlasDeRhamTwo_eq_of_globalComplexPotential (f : M → ℝ)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f ∘ (c i).symm) (c i).target)
    (η ξ : closedChartTwoForms c A)
    (hDifference : ∀ i x, x ∈ (c i).target → η.val i x - ξ.val i x =
      extDeriv (complexPotentialOneForm (f ∘ (c i).symm)) x) :
    (Submodule.Quotient.mk η : AtlasDeRhamTwo c A) = Submodule.Quotient.mk ξ := by
  rw [atlasDeRhamTwo_classes_eq_iff]
  exact ⟨globalComplexPotentialOneForm c A hT hA f hf, hDifference⟩

end

end Uniruledness.AbelianCover
