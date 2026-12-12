import Uniruledness.AbelianCover.HermitianLineDeRhamClass
import Uniruledness.AbelianCover.HolomorphicLinearChartRestriction

/-!
# Restriction of Hermitian curvature to a holomorphic submanifold
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Filter Set
open scoped ContDiff Topology

noncomputable section

variable {M N E F I J : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph N F}
  {f : N → M} (k : J → I) (L : J → F →L[ℂ] E)
  (hL : ∀ j x, x ∈ (d j).target → L j x ∈ (c (k j)).target ∧
    f ((d j).symm x) = (c (k j)).symm (L j x))
  (hC : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ ((c i).symm.trans (c j)) x)
  (hD : ∀ i j x, x ∈ ((d i).symm.trans (d j)).source → AnalyticAt ℂ ((d i).symm.trans (d j)) x)

include hL hC hD in
/-- Restricting a closed real two-form gives a closed real two-form
on the submanifold. -/
def linearChartRestrictionClosedTwoForms :
    closedChartTwoForms c (holomorphicAtlasDerivative c) →ₗ[ℝ]
      closedChartTwoForms d (holomorphicAtlasDerivative d) where
  toFun β := by
    let η : smoothCompatibleChartForms c (holomorphicAtlasDerivative c) 2 := ⟨β.val, β.property.1⟩
    let γ := linearChartRestrictionForms k L hL hC hD 2 η
    refine ⟨γ.val, γ.property, fun i x hx => ?_⟩
    change extDeriv ((linearChartRestrictionForms k L hL hC hD 2 η).val i) x = 0
    rw [linearChartRestrictionForms_extDeriv k L hL hC hD η i x hx,
      show extDeriv (η.val (k i)) (L i x) = 0 from closedChartTwoForms_closed β (k i) _ (hL i x hx).1]
    exact map_zero (compContinuousLinearMapₗ _)
  map_add' β γ := by
    apply Subtype.ext
    funext i x
    exact map_add (compContinuousLinearMapₗ _) _ _
  map_smul' r β := by
    apply Subtype.ext
    funext i x
    exact map_smul (compContinuousLinearMapₗ _) r _

include hL hC hD in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem linearChartRestrictionClosedTwoForms_mem_exact
    (β : closedChartTwoForms c (holomorphicAtlasDerivative c))
    (hβ : β ∈ exactChartTwoForms c (holomorphicAtlasDerivative c)) :
    linearChartRestrictionClosedTwoForms k L hL hC hD β ∈
      exactChartTwoForms d (holomorphicAtlasDerivative d) := by
  obtain ⟨θ, hθ⟩ := hβ
  refine ⟨linearChartRestrictionForms k L hL hC hD 1 θ, fun i x hx => ?_⟩
  rw [linearChartRestrictionForms_extDeriv k L hL hC hD θ i x hx]
  change (β.val (k i) (L i x)).compContinuousLinearMap ((L i).restrictScalars ℝ) = _
  rw [hθ (k i) _ (hL i x hx).1]

include hL hC hD in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction in linear submanifold coordinates descends to real
degree-two de Rham classes. -/
def linearChartRestrictionDeRhamTwo :
    AtlasDeRhamTwo c (holomorphicAtlasDerivative c) →ₗ[ℝ]
      AtlasDeRhamTwo d (holomorphicAtlasDerivative d) := by
  let C := exactChartTwoForms c (holomorphicAtlasDerivative c)
  let D := exactChartTwoForms d (holomorphicAtlasDerivative d)
  let P : closedChartTwoForms c (holomorphicAtlasDerivative c) →ₗ[ℝ]
      closedChartTwoForms d (holomorphicAtlasDerivative d) :=
    linearChartRestrictionClosedTwoForms k L hL hC hD
  let restrictClass (a : AtlasDeRhamTwo c (holomorphicAtlasDerivative c)) :
      AtlasDeRhamTwo d (holomorphicAtlasDerivative d) :=
    Quotient.liftOn a (fun β => Submodule.Quotient.mk (P β)) fun β γ h => by
      have hExact : β - γ ∈ C := (Submodule.quotientRel_def (R := ℝ) C (x := β) (y := γ)).mp h
      have hSub : P (β - γ) = P β - P γ := by
        apply Subtype.ext
        funext i x
        rfl
      rw [Submodule.Quotient.eq, ← hSub]
      exact linearChartRestrictionClosedTwoForms_mem_exact k L hL hC hD (β - γ) hExact
  refine ⟨⟨restrictClass, ?_⟩, ?_⟩
  · intro a b
    refine Quotient.inductionOn a fun β => Quotient.inductionOn b fun γ => ?_
    change (Submodule.Quotient.mk (P (β + γ)) : AtlasDeRhamTwo d (holomorphicAtlasDerivative d)) =
      Submodule.Quotient.mk (P β) + Submodule.Quotient.mk (P γ)
    rw [P.map_add]
    rfl
  · intro r a
    refine Quotient.inductionOn a fun β => ?_
    change (Submodule.Quotient.mk (P (r • β)) : AtlasDeRhamTwo d (holomorphicAtlasDerivative d)) =
      r • Submodule.Quotient.mk (P β)
    rw [P.map_smul]
    rfl

variable {g : I → I → E → ℂ}

/-- Restrict a Hermitian line metric along the holomorphic map that
is linear on the given pairs of source and target charts. -/
def ChartHermitianLineMetric.linearChartRestriction (m : ChartHermitianLineMetric c g) :
    ChartHermitianLineMetric d (fun i j x => g (k i) (k j) (L i x)) where
  density i x := m.density (k i) (L i x)
  smooth i := (m.smooth (k i)).comp ((L i).restrictScalars ℝ).contDiff.contDiffOn
    (fun x hx => (hL i x hx).1)
  positive i x hx := m.positive (k i) _ (hL i x hx).1
  transition i j q hi hj := by
    have hI := hL i (d i q) ((d i).map_source hi)
    have hJ := hL j (d j q) ((d j).map_source hj)
    rw [(d i).left_inv hi] at hI
    rw [(d j).left_inv hj] at hJ
    have hi' : f q ∈ (c (k i)).source := hI.2.symm ▸ (c (k i)).map_target hI.1
    have hj' : f q ∈ (c (k j)).source := hJ.2.symm ▸ (c (k j)).map_target hJ.1
    have hI' : c (k i) (f q) = L i (d i q) := by
      rw [hI.2, (c (k i)).right_inv hI.1]
    have hJ' : c (k j) (f q) = L j (d j q) := by
      rw [hJ.2, (c (k j)).right_inv hJ.1]
    simpa only [hI', hJ'] using m.transition (k i) (k j) (f q) hi' hj'

variable
  (hg : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ (g i j) x)
  (hg₀ : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → g i j x ≠ 0)

include hL hg hg₀ in
omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
theorem lineTransition_linearChartRestriction (i j : J) (x : F)
    (hx : x ∈ ((d i).symm.trans (d j)).source) :
    AnalyticAt ℂ (fun y => g (k i) (k j) (L i y)) x ∧ g (k i) (k j) (L i x) ≠ 0 := by
  have hMem := linearChartRestriction_transition_mem k L hL i j x hx
  exact ⟨(hg _ _ _ hMem).comp ((L i).analyticAt x), hg₀ _ _ _ hMem⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The curvature class of the restricted line is the restriction
of the ambient curvature class. -/
theorem linearChartRestrictionDeRhamTwo_curvature (m : ChartHermitianLineMetric c g) :
    let ambientCurvature := chartHermitianLineMetricCurvature c (holomorphicAtlasDerivative c) g hC
      (fun i j x hx => (hC i j x hx).differentiableAt.hasFDerivAt) hg hg₀ m
    let n := m.linearChartRestriction k L hL
    let G (i j : J) (x : F) := g (k i) (k j) (L i x)
    let h := lineTransition_linearChartRestriction k L hL hg hg₀
    linearChartRestrictionDeRhamTwo k L hL hC hD (Submodule.Quotient.mk ambientCurvature) =
      Submodule.Quotient.mk (chartHermitianLineMetricCurvature d (holomorphicAtlasDerivative d) G hD
        (fun i j x hx => (hD i j x hx).differentiableAt.hasFDerivAt)
        (fun i j x hx => (h i j x hx).1) (fun i j x hx => (h i j x hx).2) n) := by
  let n := m.linearChartRestriction k L hL
  let ambientCurvature := chartHermitianLineMetricCurvature c (holomorphicAtlasDerivative c) g hC
    (fun i j x hx => (hC i j x hx).differentiableAt.hasFDerivAt) hg hg₀ m
  change (Submodule.Quotient.mk (linearChartRestrictionClosedTwoForms k L hL hC hD ambientCurvature) :
    AtlasDeRhamTwo d (holomorphicAtlasDerivative d)) = _
  rw [atlasDeRhamTwo_classes_eq_iff]
  refine ⟨0, fun i x hx => ?_⟩
  let D := (L i).restrictScalars ℝ
  have hM := ((m.smooth (k i)).contDiffAt ((c (k i)).open_target.mem_nhds (hL i x hx).1)).of_le
    (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hPull := hermitianLineCurvature_pullback
    (q := n.density i) (g := fun _ : F => 1) ((L i).analyticAt x) hM
    (m.positive (k i) _ (hL i x hx).1) analyticAt_const one_ne_zero
    (Filter.Eventually.of_forall fun y => by simp [n, ChartHermitianLineMetric.linearChartRestriction])
  have hD' : fderiv ℝ (L i : F → E) x = D := D.hasFDerivAt.fderiv
  rw [hD'] at hPull
  change (hermitianLineCurvature (m.density (k i)) (L i x)).compContinuousLinearMap D -
    hermitianLineCurvature (n.density i) x = extDeriv (0 : F → F [⋀^Fin 1]→L[ℝ] ℝ) x
  rw [hPull, sub_self, chartForm_extDeriv_zero]

end

end Uniruledness.AbelianCover
