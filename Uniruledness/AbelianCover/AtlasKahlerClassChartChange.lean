import Uniruledness.AbelianCover.HolomorphicAtlasChange
import Uniruledness.AbelianCover.RealOneOneChartClasses

/-!
# Real (1,1) and Kähler classes under an analytic change of atlas
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped Topology

noncomputable section

variable {M E I J : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph M E} {s : M → J}
  (hCC : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ ((c i).symm.trans (c j)) x)
  (hDD : ∀ i j x, x ∈ ((d i).symm.trans (d j)).source → AnalyticAt ℂ ((d i).symm.trans (d j)) x)
  (hCD : ∀ i j x, x ∈ ((c i).symm.trans (d j)).source → AnalyticAt ℂ ((c i).symm.trans (d j)) x)
  (hs : ∀ p, p ∈ (d (s p)).source)

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
/-- The derivative of a holomorphic transition with holomorphic inverse is injective. -/
theorem analyticChartTransition_fderiv_injective (a b : OpenPartialHomeomorph M E) (x : E)
    (hx : x ∈ (a.symm.trans b).source) (hF : AnalyticAt ℂ (a.symm.trans b) x)
    (hG : AnalyticAt ℂ (b.symm.trans a) ((a.symm.trans b) x)) :
    Function.Injective (fderiv ℂ (a.symm.trans b) x) := by
  let F := a.symm.trans b
  let G := b.symm.trans a
  have hNear : (G : E → E) ∘ F =ᶠ[𝓝 x] id := by
    filter_upwards [F.open_source.eventually_mem hx] with y hy
    change a (b.symm (b (a.symm y))) = y
    have hyB : a.symm y ∈ b.source := hy.2
    have hyA : y ∈ a.target := hy.1
    rw [b.left_inv hyB, a.right_inv hyA]
  have hD := fderiv_comp x hG.differentiableAt hF.differentiableAt
  change fderiv ℂ ((G : E → E) ∘ F) x = (fderiv ℂ G (F x)).comp (fderiv ℂ F x) at hD
  rw [hNear.fderiv_eq (𝕜 := ℂ), fderiv_id] at hD
  intro u v h
  have hu := DFunLike.congr_fun hD u
  have hv := DFunLike.congr_fun hD v
  exact hu.trans ((congrArg (fderiv ℂ G (F x)) h).trans hv.symm)

include hCC hDD hCD hs in
set_option backward.isDefEq.respectTransparency false in
private theorem closedChartTwoForms_change_mem_realOneOne
    {η : closedChartTwoForms d (holomorphicAtlasDerivative d)}
    (hη : η ∈ realOneOneChartForms d (holomorphicAtlasDerivative d)) :
    closedChartTwoForms_change hCC hDD hCD hs η ∈ realOneOneChartForms c (holomorphicAtlasDerivative c) := by
  intro i x hx v w
  let j := s ((c i).symm x)
  let T := (c i).symm.trans (d j)
  let L := fderiv ℂ T x
  have ht : x ∈ T.source := ⟨hx, hs _⟩
  have hy : T x ∈ (d j).target := (d j).map_source ht.2
  have hD : fderiv ℝ (T : E → E) x = L.restrictScalars ℝ :=
    (hCD i j x ht).differentiableAt.fderiv_restrictScalars ℝ
  change (η.val j (T x)).compContinuousLinearMap (fderiv ℝ (T : E → E) x) ![Complex.I • v, Complex.I • w] =
    (η.val j (T x)).compContinuousLinearMap (fderiv ℝ (T : E → E) x) ![v,w]
  rw [hD]
  have hApply (u v : E) : ((L.restrictScalars ℝ) ∘ ![u,v]) = ![L u,L v] := by
    funext k
    fin_cases k <;> rfl
  change η.val j (T x) ((L.restrictScalars ℝ) ∘ ![Complex.I • v, Complex.I • w]) =
    η.val j (T x) ((L.restrictScalars ℝ) ∘ ![v,w])
  rw [hApply, hApply, L.map_smul, L.map_smul]
  exact hη j (T x) hy (L v) (L w)

/-- Rewriting a real (1,1) cohomology class in a compatible atlas preserves its type. -/
theorem atlasDeRhamTwo_change_mem_realOneOne
    {a : AtlasDeRhamTwo d (holomorphicAtlasDerivative d)}
    (ha : a ∈ realOneOneChartClasses d (holomorphicAtlasDerivative d)) :
    atlasDeRhamTwo_change hCC hDD hCD hs a ∈ realOneOneChartClasses c (holomorphicAtlasDerivative c) := by
  obtain ⟨η, hη, rfl⟩ := ha
  exact ⟨closedChartTwoForms_change hCC hDD hCD hs η,
    closedChartTwoForms_change_mem_realOneOne hCC hDD hCD hs hη, rfl⟩

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Rewriting a Kähler cohomology class in a compatible atlas preserves positivity. -/
theorem atlasDeRhamTwo_change_mem_kahler
    (hDC : ∀ i j x, x ∈ ((d i).symm.trans (c j)).source → AnalyticAt ℂ ((d i).symm.trans (c j)) x)
    {a : AtlasDeRhamTwo d (holomorphicAtlasDerivative d)}
    (ha : a ∈ kahlerChartClasses d (holomorphicAtlasDerivative d)) :
    atlasDeRhamTwo_change hCC hDD hCD hs a ∈ kahlerChartClasses c (holomorphicAtlasDerivative c) := by
  obtain ⟨η, hη, hPos, rfl⟩ := ha
  refine ⟨closedChartTwoForms_change hCC hDD hCD hs η,
    closedChartTwoForms_change_mem_realOneOne hCC hDD hCD hs hη, ?_, rfl⟩
  intro i x hx
  let j := s ((c i).symm x)
  let T := (c i).symm.trans (d j)
  have ht : x ∈ T.source := ⟨hx, hs _⟩
  have hy : T x ∈ (d j).target := (d j).map_source ht.2
  have hR : T x ∈ ((d j).symm.trans (c i)).source :=
    ⟨hy, by
      change (d j).symm (d j ((c i).symm x)) ∈ (c i).source
      have hD : (c i).symm x ∈ (d j).source := hs _
      rw [(d j).left_inv hD]
      exact (c i).map_target hx⟩
  change PositiveOnComplexLines ((η.val j (T x)).compContinuousLinearMap (fderiv ℝ (T : E → E) x))
  rw [(hCD i j x ht).differentiableAt.fderiv_restrictScalars ℝ]
  exact positiveOnComplexLines_pullback (hPos j (T x) hy) _
    (analyticChartTransition_fderiv_injective (c i) (d j) x ht (hCD i j x ht) (hDC j i (T x) hR))

end

end Uniruledness.AbelianCover
