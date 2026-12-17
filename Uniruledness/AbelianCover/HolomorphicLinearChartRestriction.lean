import Uniruledness.AbelianCover.HolomorphicAtlasChange

/-!
# Restriction of atlas forms to a holomorphic submanifold in linear coordinates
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

include hL in
omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
/-- An overlap point of the submanifold charts lands in the corresponding ambient overlap. -/
theorem linearChartRestriction_transition_mem (i j : J) (x : F)
    (hx : x ∈ ((d i).symm.trans (d j)).source) :
    L i x ∈ ((c (k i)).symm.trans (c (k j))).source := by
  let T := (d i).symm.trans (d j)
  have hy : T x ∈ (d j).target := (T.map_source hx).1
  have hInv : (d j).symm (T x) = (d i).symm x := (d j).left_inv hx.2
  have h₁ := hL i x hx.1
  have h₂ := hL j (T x) hy
  change L i x ∈ (c (k i)).target ∧ (c (k i)).symm (L i x) ∈ (c (k j)).source
  refine ⟨h₁.1, ?_⟩
  rw [← h₁.2, ← hInv, h₂.2]
  exact (c (k j)).map_target h₂.1

include hL in
omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
private theorem linearChartRestriction_transition (i j : J) (x : F)
    (hx : x ∈ ((d i).symm.trans (d j)).source) :
    ((c (k i)).symm.trans (c (k j))) (L i x) = L j (((d i).symm.trans (d j)) x) := by
  let T := (d i).symm.trans (d j)
  have h₁ := (hL i x hx.1).2
  have h₂ := hL j (T x) (T.map_source hx).1
  have hInv : (d j).symm (T x) = (d i).symm x := (d j).left_inv hx.2
  change c (k j) ((c (k i)).symm (L i x)) = L j (T x)
  rw [← h₁, ← hInv, h₂.2, (c (k j)).right_inv h₂.1]

include hL hC hD in
set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem linearChartRestriction_transition_fderiv (i j : J) (x : F)
    (hx : x ∈ ((d i).symm.trans (d j)).source) :
    (holomorphicAtlasDerivative c (k i) (k j) (L i x)).comp (L i) =
      (L j).comp (holomorphicAtlasDerivative d i j x) := by
  let T := (d i).symm.trans (d j)
  let U := (c (k i)).symm.trans (c (k j))
  have hNear : (U ∘ L i : F → E) =ᶠ[𝓝 x] L j ∘ T := by
    filter_upwards [T.open_source.eventually_mem hx] with y hy
    exact linearChartRestriction_transition k L hL i j y hy
  have h₁ := (hC (k i) (k j) _ (linearChartRestriction_transition_mem k L hL i j x hx)).differentiableAt.hasFDerivAt
  have h₂ := (hD i j x hx).differentiableAt.hasFDerivAt
  have hP := h₁.comp x (L i).hasFDerivAt
  have hQ := (L j).hasFDerivAt.comp x h₂
  exact hP.fderiv.symm.trans ((hNear.fderiv_eq (𝕜 := ℂ)).trans hQ.fderiv)

include hL hC hD in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback via a chartwise linear submanifold coordinate map
preserves smoothness and overlap compatibility. -/
def linearChartRestrictionForms (n : ℕ) :
    smoothCompatibleChartForms c (holomorphicAtlasDerivative c) n →ₗ[ℝ]
      smoothCompatibleChartForms d (holomorphicAtlasDerivative d) n where
  toFun β := ⟨(fun i x => (β.val (k i) (L i x)).compContinuousLinearMap ((L i).restrictScalars ℝ)), by
    refine ⟨?_, ?_⟩
    · intro i
      let D := (L i).restrictScalars ℝ
      let C : (E [⋀^Fin n]→L[ℝ] ℝ) →L[ℝ] (F [⋀^Fin n]→L[ℝ] ℝ) := compContinuousLinearMapCLM D
      exact C.contDiff.comp_contDiffOn ((smoothCompatibleChartForms_smooth β.property (k i)).comp
        D.contDiff.contDiffOn (fun x hx => (hL i x hx).1))
    · intro i j x hx
      let T := (d i).symm.trans (d j)
      let U := (c (k i)).symm.trans (c (k j))
      let B := holomorphicAtlasDerivative c (k i) (k j) (L i x)
      let A := holomorphicAtlasDerivative d i j x
      have hForm := smoothCompatibleChartForms_pullback β.property (k i) (k j) (L i x)
        (linearChartRestriction_transition_mem k L hL i j x hx)
      have hP : U (L i x) = L j (T x) := linearChartRestriction_transition k L hL i j x hx
      have hF : B.comp (L i) = (L j).comp A :=
        linearChartRestriction_transition_fderiv k L hL hC hD i j x hx
      change (β.val (k i) (L i x)).compContinuousLinearMap ((L i).restrictScalars ℝ) =
        ((β.val (k j) (L j (T x))).compContinuousLinearMap ((L j).restrictScalars ℝ)).compContinuousLinearMap
          (A.restrictScalars ℝ)
      rw [hForm, hP]
      ext v
      change β.val (k j) (L j (T x)) (fun a => B (L i (v a))) =
        β.val (k j) (L j (T x)) (fun a => L j (A (v a)))
      congr 1
      funext a
      exact DFunLike.congr_fun hF (v a)⟩
  map_add' β γ := by
    apply Subtype.ext
    funext i x
    exact map_add (compContinuousLinearMapₗ _) _ _
  map_smul' r β := by
    apply Subtype.ext
    funext i x
    exact map_smul (compContinuousLinearMapₗ _) r _

include hL hC hD in
/-- Exterior differentiation commutes with restricting a form in
linear submanifold coordinates. -/
theorem linearChartRestrictionForms_extDeriv {n : ℕ}
    (β : smoothCompatibleChartForms c (holomorphicAtlasDerivative c) n)
    (i : J) (x : F) (hx : x ∈ (d i).target) :
    extDeriv ((linearChartRestrictionForms k L hL hC hD n β).val i) x =
      (extDeriv (β.val (k i)) (L i x)).compContinuousLinearMap ((L i).restrictScalars ℝ) := by
  let D := (L i).restrictScalars ℝ
  have hβ : DifferentiableAt ℝ (β.val (k i)) (L i x) :=
    ((smoothCompatibleChartForms_smooth β.property (k i)).contDiffAt
      ((c (k i)).open_target.mem_nhds (hL i x hx).1)).differentiableAt (by simp)
  change extDeriv (fun y => (β.val (k i) (D y)).compContinuousLinearMap D) x =
    (extDeriv (β.val (k i)) (D x)).compContinuousLinearMap D
  have hDiff (y : F) : fderiv ℝ (D : F → E) y = D := D.hasFDerivAt.fderiv
  have h := extDeriv_pullback (f := (D : F → E)) hβ (D.contDiff.contDiffAt (n := 2)) (by simp)
  simpa only [hDiff] using h

end

end Uniruledness.AbelianCover
