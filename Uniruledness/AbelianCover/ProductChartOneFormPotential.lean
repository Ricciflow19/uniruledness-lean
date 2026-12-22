import Uniruledness.AbelianCover.CoordinateClosedProductOneForms
import Uniruledness.AbelianCover.HorizontalAtlasOneFormExactness
import Uniruledness.AbelianCover.LocallyConstantChartFunctions

/-!
# Closed one-forms over a vertical coordinate domain
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Filter Set
open scoped ContDiff Topology

noncomputable section

variable {M E F I : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private abbrev Cov := (E × F) →L[ℝ] ℝ

private def horizontalPart : Cov (E := E) (F := F) →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ E (E × F) ℝ).flip (ContinuousLinearMap.inl ℝ E F)

private abbrev transition (c : I → OpenPartialHomeomorph M E) (i j : I) :=
  (c i).symm.trans (c j)

set_option backward.isDefEq.respectTransparency false in
omit [CompleteSpace E] in
private theorem hasFDerivAt_transition_prodId
    {C : E → E} {p : E × F} (hC : AnalyticAt ℂ C p.1) :
    HasFDerivAt (fun z : E × F => (C z.1, z.2))
      (((fderiv ℂ C p.1).restrictScalars ℝ).prodMap (ContinuousLinearMap.id ℝ F)) p := by
  have h := (hC.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp p
    (ContinuousLinearMap.fst ℝ E F).hasFDerivAt
  have hProd := h.prodMk (ContinuousLinearMap.snd ℝ E F).hasFDerivAt
  change HasFDerivAt (fun z : E × F => (C z.1, z.2)) _ p at hProd
  simpa only [ContinuousLinearMap.prodMap, ContinuousLinearMap.id_comp] using hProd

set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A compatible closed one-form over a simply connected first factor and
a vertical coordinate domain is exact if its restriction to the distinguished
vertical fiber is zero. Its primitive vanishes on that fiber. -/
theorem exists_productChartOneFormPotential [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    (c : I → OpenPartialHomeomorph M E) (s : M → I) (hs : ∀ p, p ∈ (c (s p)).source)
    (hc : ∀ i j x, x ∈ (transition c i j).source → AnalyticAt ℂ (transition c i j) x)
    {T : Set F} (hT : IsOpen T) (θ : I → E × F → Cov (E := E) (F := F))
    (hθ : ∀ i, ContDiffOn ℝ ∞ (θ i) ((c i).target ×ˢ T))
    (hCompat : ∀ i j x, x ∈ (transition c i j).source → ∀ q ∈ T,
      let C := transition c i j
      θ i (x, q) = (θ j (C x, q)).comp
        (((fderiv ℂ C x).restrictScalars ℝ).prodMap (ContinuousLinearMap.id ℝ F)))
    (hClosed : ∀ i z, z ∈ (c i).target ×ˢ T →
      extDeriv (fun p => ofSubsingleton ℝ (E × F) ℝ (0 : Fin 1) (θ i p)) z = 0)
    (o : M) (hZero : ∀ q ∈ T, ∀ v : F, θ (s o) (c (s o) o, q) (0, v) = 0) :
    ∃ g : M × F → ℝ, (∀ y, g (o, y) = 0) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun x : E × F => g ((c i).symm x.1, x.2)) ((c i).target ×ˢ T)) ∧
      ∀ i z, z ∈ (c i).target ×ˢ T →
        HasFDerivAt (fun w : E × F => g ((c i).symm w.1, w.2)) (θ i z) z := by
  let L := horizontalPart (E := E) (F := F)
  have hHor (i : I) (z : E × F) : L (θ i z) = (θ i z).comp (ContinuousLinearMap.inl ℝ E F) := rfl
  have hOpen (i : I) : IsOpen ((c i).target ×ˢ T) := (c i).open_target.prod hT
  obtain ⟨g, hg₀, hg, hgHor⟩ := exists_horizontalAtlasOneFormPotential c s hs hc hT
    (fun i z => L (θ i z)) (fun i => L.contDiff.comp_contDiffOn (hθ i)) (by
      intro i j x hx q hq
      change L (θ i (x, q)) = _
      rw [hHor, hCompat i j x hx q hq, hHor]
      apply ContinuousLinearMap.ext
      intro u
      rfl) (by
      intro i q hq x hx u v
      simpa only [Function.comp_def, hHor] using closedProductOneForm_horizontalDerivative_symmetric
        (((hθ i).contDiffAt ((hOpen i).mem_nhds ⟨hx, hq⟩)).differentiableAt (by simp))
        (hClosed i (x, q) ⟨hx, hq⟩) u v) o
  let G (i : I) (p : E × F) := g ((c i).symm p.1, p.2)
  let δ (i : I) (p : E × F) : Cov (E := E) (F := F) := θ i p - fderiv ℝ (G i) p
  have hGD (i : I) (z : E × F) (hz : z ∈ (c i).target ×ˢ T) :
      HasFDerivAt (G i) (fderiv ℝ (G i) z) z :=
    (((hg i).contDiffAt ((hOpen i).mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hδH (i : I) (z : E × F) (hz : z ∈ (c i).target ×ˢ T) (u : E) : δ i z (u, 0) = 0 := by
    have hG := (hGD i z hz).comp z.1 (coordinateHorizontalInsert_hasFDerivAt z.1 z.2)
    have hD := (hgHor i z.1 hz.1 z.2 hz.2).unique hG
    have hEq := DFunLike.congr_fun hD u
    change (θ i z).comp (ContinuousLinearMap.inl ℝ E F) u = _ at hEq
    exact sub_eq_zero.mpr hEq
  have hδS (i : I) (z : E × F) (hz : z ∈ (c i).target ×ˢ T) : ContDiffAt ℝ ∞ (δ i) z :=
    ((hθ i).contDiffAt ((hOpen i).mem_nhds hz)).sub
      (((hg i).contDiffAt ((hOpen i).mem_nhds hz)).fderiv_right (by simp))
  let A := (ofSubsingletonLIE (𝕜 := ℝ) (E := E × F) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have hδD (i : I) (z : E × F) (hz : z ∈ (c i).target ×ˢ T) :
      extDeriv (fun p => ofSubsingleton ℝ (E × F) ℝ (0 : Fin 1) (δ i p)) z = 0 := by
    have hθD := ((hθ i).contDiffAt ((hOpen i).mem_nhds hz)).differentiableAt (by simp)
    have hGD' := (((hg i).contDiffAt ((hOpen i).mem_nhds hz)).fderiv_right (by simp)).differentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)
    change extDeriv (A ∘ δ i) z = 0
    have hA : A ∘ δ i = (A ∘ θ i) + (-1 : ℝ) • (A ∘ fderiv ℝ (G i)) := by
      funext w
      change A (θ i w - fderiv ℝ (G i) w) = A (θ i w) + (-1 : ℝ) • A (fderiv ℝ (G i) w)
      rw [A.map_sub, neg_one_smul, sub_eq_add_neg]
    rw [hA, extDeriv_add (A.differentiableAt.comp z hθD) ((A.differentiableAt.comp z hGD').const_smul _),
      extDeriv_smul]
    change extDeriv (fun p => ofSubsingleton ℝ (E × F) ℝ (0 : Fin 1) (θ i p)) z +
      (-1 : ℝ) • extDeriv (fun p => ofSubsingleton ℝ (E × F) ℝ (0 : Fin 1) (fderiv ℝ (G i) p)) z = 0
    rw [hClosed i z hz, coordinateDifferential_closed
      (((hg i).contDiffAt ((hOpen i).mem_nhds hz)).of_le (by simp)), smul_zero, add_zero]
  have hδCompat (i j : I) (x : E) (hx : x ∈ (transition c i j).source) (q : F) (hq : q ∈ T) :
      ∀ v : F, δ i (x, q) (0, v) = δ j (transition c i j x, q) (0, v) := by
    let C := transition c i j
    let D := ((fderiv ℂ C x).restrictScalars ℝ).prodMap (ContinuousLinearMap.id ℝ F)
    have hNear : G i =ᶠ[𝓝 (x, q)] G j ∘ fun z : E × F => (C z.1, z.2) := by
      have hC : ContinuousAt (Prod.fst : E × F → E) (x, q) := continuousAt_fst
      filter_upwards [hC.eventually (C.open_source.eventually_mem hx)] with z hz
      exact congrArg (fun p => g (p, z.2)) ((c j).left_inv hz.2).symm
    have hGrad : fderiv ℝ (G i) (x, q) = (fderiv ℝ (G j) (C x, q)).comp D :=
      (hNear.fderiv_eq (𝕜 := ℝ)).trans (((hGD j (C x, q) ⟨(c j).map_source hx.2, hq⟩).comp
        (x, q) (hasFDerivAt_transition_prodId (hc i j x hx))).fderiv)
    intro v
    have hΘ := hCompat i j x hx q hq
    change θ i (x, q) = (θ j (C x, q)).comp D at hΘ
    change (θ i (x, q) - fderiv ℝ (G i) (x, q)) (0, v) =
      (θ j (C x, q) - fderiv ℝ (G j) (C x, q)) (0, v)
    rw [hΘ, hGrad]
    have hV : D (0, v) = (0, v) := by simp [D, ContinuousLinearMap.coe_prodMap']
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, hV]
  refine ⟨g, hg₀, hg, fun i z hz => ?_⟩
  suffices hδ : δ i z = 0 by
    have hEq : θ i z = fderiv ℝ (G i) z := sub_eq_zero.mp hδ
    rw [hEq]
    exact hGD i z hz
  have hV (v : F) : δ i z (0, v) = 0 := by
    let q := z.2
    let f (p : M) := δ (s p) (c (s p) p, q) (0, v)
    have hF (j : I) (x : E) (hx : x ∈ (c j).target) :
        f ((c j).symm x) = δ j (x, q) (0, v) := by
      let p := (c j).symm x
      have hS : x ∈ (transition c j (s p)).source := ⟨hx, hs p⟩
      exact (hδCompat j (s p) x hS q hz.2 v).symm
    have hLC := isLocallyConstant_of_chart_fderiv_eq_zero c s hs f fun j x hx => by
      have hNear : f ∘ (c j).symm =ᶠ[𝓝 x] fun u => δ j (u, q) (0, v) :=
        ((c j).open_target.eventually_mem hx).mono (fun _ hw => hF j _ hw)
      have hS := (hδS j (x, q) ⟨hx, hz.2⟩).differentiableAt (by simp)
      have hDiff := (ContinuousLinearMap.apply ℝ ℝ ((0, v) : E × F)).differentiableAt.comp x
        (hS.comp x (coordinateHorizontalInsert_hasFDerivAt x q).differentiableAt)
      have hX : (x, q) ∈ (c j).target ×ˢ T := ⟨hx, hz.2⟩
      have hEq := closedProductOneForm_verticalDerivative_eq_zero hS (hδD j (x, q) ⟨hx, hz.2⟩)
        (((hOpen j).eventually_mem hX).mono (fun w hw u => hδH j w hw u)) v
      exact ⟨hDiff.congr_of_eventuallyEq hNear, (hNear.fderiv_eq (𝕜 := ℝ)).trans hEq⟩
    rw [← hF i z.1 hz.1, hLC.apply_eq_of_preconnectedSpace _ o]
    let x := c (s o) o
    have hx : x ∈ (c (s o)).target := (c (s o)).map_source (hs o)
    have hInv : (c (s o)).symm x = o := (c (s o)).left_inv (hs o)
    have hW : HasFDerivAt (fun t : F => (x, t)) (ContinuousLinearMap.inr ℝ E F) q := by
      have h := (hasFDerivAt_const (𝕜 := ℝ) x q).prodMk (hasFDerivAt_id q)
      change HasFDerivAt (fun t : F => (x, t)) _ q at h
      exact h
    have hGrad := (hGD (s o) (x, q) ⟨hx, hz.2⟩).comp q hW
    have hC : (G (s o) ∘ fun t : F => (x, t)) = fun _ => 0 := by
      funext t
      change g ((c (s o)).symm x, t) = 0
      rw [hInv, hg₀]
    rw [hC] at hGrad
    have hGradV := DFunLike.congr_fun (hGrad.unique (hasFDerivAt_const 0 q)) v
    change fderiv ℝ (G (s o)) (x, q) (0, v) = 0 at hGradV
    change θ (s o) (x, q) (0, v) - fderiv ℝ (G (s o)) (x, q) (0, v) = 0
    rw [hZero q hz.2 v, hGradV, sub_self]
  apply ContinuousLinearMap.ext
  intro w
  rw [show w = (w.1, 0) + (0, w.2) from by ext <;> simp, map_add, hδH i z hz, hV]
  exact zero_add _

end

end Uniruledness.AbelianCover
