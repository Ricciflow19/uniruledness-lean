import Uniruledness.AbelianCover.IncidenceIntervalHalfSpace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A global smooth interior coordinate chart from a real two-plane times a complex line
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev W := Fin 2 → ℝ
private abbrev V := W × ℂ
private abbrev U := Fin 3 → ℝ
private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev H := EuclideanHalfSpace 4

/-- A smooth embedding of the real four-dimensional model into the
strictly positive normal-coordinate region of the standard half-space. -/
def fourInteriorAmbient (p : V) : E :=
  incidenceParameterLinearEquiv (Real.exp (p.1 0), ![p.1 1, p.2.re, p.2.im])

/-- Its ordinary Euclidean extension inverse, using the logarithm of
the positive first coordinate. -/
def fourInteriorAmbientInverse (z : E) : V :=
  let u := incidenceParameterLinearEquiv.symm z
  (![Real.log u.1, u.2 0], Complex.equivRealProdCLM.symm (u.2 1, u.2 2))

@[simp] theorem fourInteriorAmbient_first (p : V) : fourInteriorAmbient p 0 = Real.exp (p.1 0) := rfl

theorem fourInteriorAmbient_contDiff : ContDiff ℝ ∞ fourInteriorAmbient := by
  have h0 : ContDiff ℝ ∞ (fun p : V => p.1 0) :=
    ((ContinuousLinearMap.proj 0 : W →L[ℝ] ℝ).contDiff.comp contDiff_fst)
  have h1 : ContDiff ℝ ∞ (fun p : V => (![p.1 1, p.2.re, p.2.im] : U)) := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact (ContinuousLinearMap.proj 1 : W →L[ℝ] ℝ).contDiff.comp contDiff_fst
    · exact Complex.reCLM.contDiff.comp contDiff_snd
    · exact Complex.imCLM.contDiff.comp contDiff_snd
  exact incidenceParameterLinearEquiv.contDiff.comp ((Real.contDiff_exp.comp h0).prodMk h1)

theorem fourInteriorAmbientInverse_contDiffAt (z : E) (hz : 0 < z 0) :
    ContDiffAt ℝ ∞ fourInteriorAmbientInverse z := by
  let u := incidenceParameterLinearEquiv.symm z
  have hu : 0 < u.1 := hz
  have hLog : ContDiffAt ℝ ∞ (fun v : ℝ × U => Real.log v.1) u :=
    (Real.contDiffAt_log.mpr (ne_of_gt hu)).comp u contDiff_fst.contDiffAt
  have hW : ContDiffAt ℝ ∞ (fun v : ℝ × U => (![Real.log v.1, v.2 0] : W)) u := by
    apply contDiffAt_pi.mpr
    intro j
    fin_cases j
    · exact hLog
    · exact ((ContinuousLinearMap.proj 0 : U →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun v : ℝ × U => v.2 1) u :=
    ((ContinuousLinearMap.proj 1 : U →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun v : ℝ × U => v.2 2) u :=
    ((ContinuousLinearMap.proj 2 : U →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffAt
  have hC := Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp u (h1.prodMk h2)
  have h := (hW.prodMk hC).comp z incidenceParameterLinearEquiv.symm.contDiff.contDiffAt
  exact h

/-- A global open homeomorphism from the ordinary real four-space model onto
the interior of the standard Euclidean half-space. -/
def fourInteriorHalfSpaceChart : OpenPartialHomeomorph V H := by
  let f (p : V) : H := ⟨fourInteriorAmbient p, (Real.exp_pos _).le⟩
  let g (z : H) := fourInteriorAmbientInverse z.val
  let T : Set H := {z | 0 < z.val 0}
  have hC : Continuous (fun z : H => z.val 0) :=
    continuous_fst.comp (incidenceParameterLinearEquiv.symm.continuous.comp continuous_subtype_val)
  refine
    { toFun := f
      invFun := g
      source := univ
      target := T
      map_source' := fun p _ => Real.exp_pos _
      map_target' := fun _ _ => mem_univ _
      left_inv' := ?_
      right_inv' := ?_
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_const hC
      continuousOn_toFun := (fourInteriorAmbient_contDiff.continuous.subtype_mk _).continuousOn
      continuousOn_invFun := ?_ }
  · intro p _
    change (let u := incidenceParameterLinearEquiv.symm (incidenceParameterLinearEquiv
      (Real.exp (p.1 0), ![p.1 1, p.2.re, p.2.im]));
      (![Real.log u.1, u.2 0], Complex.equivRealProdCLM.symm (u.2 1, u.2 2))) = p
    rw [incidenceParameterLinearEquiv.symm_apply_apply]
    apply Prod.ext
    · funext j
      fin_cases j
      · exact Real.log_exp _
      · rfl
    · apply Complex.ext <;> rfl
  · intro z hz
    apply Subtype.ext
    let u := incidenceParameterLinearEquiv.symm z.val
    have hu : 0 < u.1 := hz
    change incidenceParameterLinearEquiv (Real.exp (Real.log u.1), ![u.2 0, u.2 1, u.2 2]) = z.val
    have h : (![u.2 0, u.2 1, u.2 2] : U) = u.2 := by
      funext j
      fin_cases j <;> rfl
    rw [Real.exp_log hu, h]
    exact incidenceParameterLinearEquiv.apply_symm_apply z.val
  · intro z hz
    have hS : 0 < z.val 0 := hz
    exact (((fourInteriorAmbientInverse_contDiffAt z.val hS).continuousAt).comp
      continuous_subtype_val.continuousAt).continuousWithinAt

@[simp] theorem fourInteriorHalfSpaceChart_source : fourInteriorHalfSpaceChart.source = univ := rfl

@[simp] theorem fourInteriorHalfSpaceChart_target :
    fourInteriorHalfSpaceChart.target = {z : H | 0 < z.val 0} := rfl

theorem fourInteriorHalfSpaceChart_model_apply (p : V) :
    (𝓡∂ 4) (fourInteriorHalfSpaceChart p) = fourInteriorAmbient p := rfl

theorem fourInteriorHalfSpaceChart_inverse_ambient (z : E) (hz : z ∈ range (𝓡∂ 4)) :
    fourInteriorHalfSpaceChart.symm ((𝓡∂ 4).symm z) = fourInteriorAmbientInverse z := by
  change fourInteriorAmbientInverse ((𝓡∂ 4).symm z).val = _
  rw [show ((𝓡∂ 4).symm z).val = z from (𝓡∂ 4).right_inv hz]

end

end Uniruledness.AbelianCover
