import Uniruledness.AbelianCover.CoordinateMetricBilinearForm
import Uniruledness.AbelianCover.RiemannianCoordinateMetric
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Native metrics induced by smooth immersions into real inner product spaces. -/

namespace Uniruledness.AbelianCover

open Bornology Bundle ContinuousLinearMap Filter Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 4500000

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]

private abbrev T (p : M) := TangentSpace 𝓘(ℝ, E) p
private abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

private def inducedInnerProductSection (f : M → F) (q : M) : T (E := E) q →L[ℝ] T (E := E) q →L[ℝ] ℝ :=
  letI : IsNormableSpace ℝ (T (E := E) q) := (tangentSpaceCastModel (I := 𝓘(ℝ, E)) q).isNormableSpace
  let D := mvfderiv 𝓘(ℝ, E) f q
  (innerSL ℝ (E := F)).bilinearComp D D

theorem contDiffAt_bilinearComp
    {U W X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ∞ω}
    (Q : X → Form W) (A : X → U →L[ℝ] W) (x : X)
    (hQ : ContDiffAt ℝ n Q x) (hA : ContDiffAt ℝ n A x) :
    ContDiffAt ℝ n (fun y => (Q y).bilinearComp (A y) (A y)) x := by
  let flip₁ := (ContinuousLinearMap.flipₗᵢ ℝ U W ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let flip₂ := (ContinuousLinearMap.flipₗᵢ ℝ U U ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hFlip₁ : ContDiff ℝ n (flip₁ : (U →L[ℝ] W →L[ℝ] ℝ) → (W →L[ℝ] U →L[ℝ] ℝ)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := U →L[ℝ] W →L[ℝ] ℝ) (F := W →L[ℝ] U →L[ℝ] ℝ) flip₁
  have hFlip₂ : ContDiff ℝ n (flip₂ : Form U → Form U) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Form U) (F := Form U) flip₂
  have h₁ : ContDiffAt ℝ n (fun y => (Q y).comp (A y)) x :=
    hQ.clm_comp hA
  have h₂ : ContDiffAt ℝ n (fun y => ((Q y).comp (A y)).flip) x := hFlip₁.contDiffAt.comp x h₁
  have h₃ : ContDiffAt ℝ n (fun y => ((Q y).comp (A y)).flip.comp (A y)) x := h₂.clm_comp hA
  exact hFlip₂.contDiffAt.comp x h₃

private theorem inducedInnerProductSection_chart
    (f : M → F) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (p q : M) (hq : q ∈ (chartAt E p).source) :
    let D := fderiv ℝ (f ∘ (chartAt E p).symm) (chartAt E p q)
    (trivializationAt (Form E) (fun x : M => T (E := E) x →L[ℝ] T (E := E) x →L[ℝ] ℝ) p
      ⟨q, inducedInnerProductSection f q⟩).2 = (innerSL ℝ).bilinearComp D D := by
  let e := chartAt E p
  let t := trivializationAt E (T (E := E) (M := M)) p
  have ht : q ∈ t.baseSet := hq
  have hTriv : q ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) p).baseSet := by
    change q ∈ (univ : Set M)
    trivial
  have hx : e q ∈ e.target := e.map_source hq
  have hInv : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (e.symm : E → M) (e q) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := p) _ hx).contMDiffAt
      (e.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have hD : fderiv ℝ (f ∘ e.symm) (e q) = (mvfderiv 𝓘(ℝ, E) f q).comp (t.symmL ℝ q) := by
    have hS : t.symmL ℝ q = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e.symm : E → M) (e q) := by
      rw [TangentBundle.symmL_trivializationAt hq]
      simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
      rfl
    rw [hS]
    ext v
    have hEval := mvfderiv_comp_apply_of_eq (e q) ((hf q).mdifferentiableAt (by simp)) hInv (e.left_inv hq)
      (show TangentSpace 𝓘(ℝ, E) (e q) from v)
    rw [mvfderiv_eq_fderiv] at hEval
    exact hEval
  ext v w
  rw [hom_trivializationAt_apply, inCoordinates_apply_eq₂ ht ht hTriv]
  simp only [Bundle.Trivialization.linearMapAt_apply, ite_eq_left hTriv]
  change inducedInnerProductSection f q (t.symm q v) (t.symm q w) = _
  rw [← t.symmL_apply (R := ℝ) ht, ← t.symmL_apply (R := ℝ) ht]
  change ⟪mvfderiv 𝓘(ℝ, E) f q (t.symmL ℝ q v), mvfderiv 𝓘(ℝ, E) f q (t.symmL ℝ q w)⟫_ℝ =
    ⟪fderiv ℝ (f ∘ e.symm) (e q) v, fderiv ℝ (f ∘ e.symm) (e q) w⟫_ℝ
  rw [hD]
  rfl

/-- A smooth immersion into a real inner product space induces a smooth
metric on the actual tangent bundle of its finite-dimensional domain. -/
def inducedInnerProductRiemannianMetric [FiniteDimensional ℝ E]
    (f : M → F) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hinj : ∀ q, Function.Injective (mvfderiv 𝓘(ℝ, E) f q)) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (T (E := E) (M := M)) where
  inner := inducedInnerProductSection f
  symm q u w := real_inner_comm _ _
  pos q v hv := by
    change 0 < ⟪mvfderiv 𝓘(ℝ, E) f q v, mvfderiv 𝓘(ℝ, E) f q v⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun h => hv ((hinj q) (by simpa using h))))
  isVonNBounded q := by
    let L := tangentSpaceCastModel (I := 𝓘(ℝ, E)) q
    let A := (mvfderiv 𝓘(ℝ, E) f q).comp (L.symm : E →L[ℝ] T (E := E) q)
    let Q := (innerSL ℝ).bilinearComp A A
    have hPos (v : E) (hv : v ≠ 0) : 0 < Q v v := by
      change 0 < ⟪A v, A v⟫_ℝ
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr (fun h => hv (L.symm.injective ((hinj q) (by simpa [A] using h)))))
    apply ((isVonNBounded_of_positiveBilinearForm Q hPos).image (L.symm : E →L[ℝ] T (E := E) q)).subset
    intro v hv
    refine ⟨L v, ?_, L.symm_apply_apply v⟩
    change ⟪A (L v), A (L v)⟫_ℝ < 1
    change ⟪mvfderiv 𝓘(ℝ, E) f q v, mvfderiv 𝓘(ℝ, E) f q v⟫_ℝ < 1 at hv
    simpa only [A, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hv
  contMDiff := by
    intro p
    let t := trivializationAt (Form E) (fun x : M => T (E := E) x →L[ℝ] T (E := E) x →L[ℝ] ℝ) p
    have ht := mem_baseSet_trivializationAt (Form E) (fun x : M => T (E := E) x →L[ℝ] T (E := E) x →L[ℝ] ℝ) p
    apply (Bundle.Trivialization.contMDiffAt_section_iff (s := inducedInnerProductSection f) t ht).mpr
    let e := chartAt E p
    have hp : p ∈ e.source := mem_chart_source E p
    have hx : e p ∈ e.target := e.map_source hp
    have hInv := ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := p) _ hx).contMDiffAt
      (e.open_target.mem_nhds hx))
    have hF : ContDiffAt ℝ ∞ (f ∘ e.symm) (e p) :=
      contMDiffAt_iff_contDiffAt.mp ((hf (e.symm (e p))).comp (e p) hInv)
    have hD := hF.fderiv_right (m := ∞) (by simp)
    have hChart : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e p :=
      (contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞) (x := p) p hp).contMDiffAt (e.open_source.mem_nhds hp)
    have hPull := (contDiffAt_bilinearComp (fun _ : E => innerSL ℝ (E := F)) _ (e p) contDiffAt_const hD).contMDiffAt.comp p hChart
    apply hPull.congr_of_eventuallyEq
    filter_upwards [e.open_source.eventually_mem hp] with q hq
    exact inducedInnerProductSection_chart f hf p q hq

/-- The coordinate matrix of the induced metric is the Gram matrix of
the derivative of the immersion in the chosen chart. -/
theorem inducedInnerProductRiemannianMetric_coordinateMatrix [FiniteDimensional ℝ E]
    {I : Type*} [Fintype I] [DecidableEq I] (f : M → F)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (hinj : ∀ q, Function.Injective (mvfderiv 𝓘(ℝ, E) f q))
    (p : M) (e : (I → ℝ) ≃L[ℝ] E) (x : I → ℝ) (hx : e x ∈ (chartAt E p).target) (i j : I) :
    riemannianMetricCoordinateMatrix (inducedInnerProductRiemannianMetric f hf hinj) p e x i j =
      ⟪fderiv ℝ (f ∘ (chartAt E p).symm) (e x) (e (Pi.single i 1)),
        fderiv ℝ (f ∘ (chartAt E p).symm) (e x) (e (Pi.single j 1))⟫_ℝ := by
  let q := (chartAt E p).symm (e x)
  have hq := (chartAt E p).map_target hx
  rw [riemannianMetricCoordinateMatrix_apply]
  unfold tangentMetricChartForm
  change (trivializationAt (Form E) (fun y : M => T (E := E) y →L[ℝ] T (E := E) y →L[ℝ] ℝ) p
    ⟨q, inducedInnerProductSection f q⟩).2 (e (Pi.single i 1)) (e (Pi.single j 1)) = _
  rw [inducedInnerProductSection_chart f hf p q hq, (chartAt E p).right_inv hx]
  rfl

end

end Uniruledness.AbelianCover
