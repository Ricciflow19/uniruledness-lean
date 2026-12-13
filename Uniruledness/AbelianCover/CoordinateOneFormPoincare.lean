import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A radial potential for a closed one-form with parameters
-/

namespace Uniruledness.AbelianCover

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def horizontalIntegrand (θ : E × F → E →L[ℝ] ℝ)
    (p : E × F) (t : ℝ) : ℝ :=
  θ (t • p.1, p.2) p.1

/-- The potential obtained by integrating a horizontal covector along radial segments. -/
def coordinateHorizontalOneFormPotential (θ : E × F → E →L[ℝ] ℝ) (p : E × F) : ℝ :=
  ∫ t in (0 : ℝ)..1, horizontalIntegrand θ p t

set_option backward.isDefEq.respectTransparency false in
private theorem horizontalIntegrand_contDiffOn {θ : E × F → E →L[ℝ] ℝ}
    {S : Set E} {T : Set F} {r : ℕ∞} (hθ : ContDiffOn ℝ r θ (S ×ˢ T))
    (hStar : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ S) :
    ContDiffOn ℝ r (Function.uncurry (horizontalIntegrand θ)) ((S ×ˢ T) ×ˢ Icc (0 : ℝ) 1) := by
  let U := (S ×ˢ T) ×ˢ Icc (0 : ℝ) 1
  let P (q : (E × F) × ℝ) : E × F := (q.2 • q.1.1, q.1.2)
  have hP : ContDiffOn ℝ r P U :=
    (contDiffOn_snd.smul (contDiffOn_fst.fst)).prodMk (contDiffOn_fst.snd)
  have hMap : MapsTo P U (S ×ˢ T) := fun q hq => ⟨hStar _ hq.1.1 _ hq.2, hq.1.2⟩
  exact (hθ.comp hP hMap).clm_apply contDiffOn_fst.fst

/-- The potential is jointly smooth in the chart variable and the parameter. -/
theorem coordinateHorizontalOneFormPotential_contDiffOn {θ : E × F → E →L[ℝ] ℝ}
    {S : Set E} {T : Set F} {r : ℕ∞} (hS : IsOpen S) (hT : IsOpen T)
    (hθ : ContDiffOn ℝ r θ (S ×ˢ T)) (hStar : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ S) :
    ContDiffOn ℝ r (coordinateHorizontalOneFormPotential θ) (S ×ˢ T) := by
  exact ContDiffOn.parametric_intervalIntegral (hS.prod hT)
    (by rw [uIcc_of_le zero_le_one]; exact horizontalIntegrand_contDiffOn hθ hStar)

private def horizontalIntegrandDerivative (α : E → E →L[ℝ] ℝ) (x : E) (t : ℝ) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ x).comp (t • fderiv ℝ α (t • x)) + α (t • x)

set_option backward.isDefEq.respectTransparency false in
private theorem hasFDerivAt_horizontalIntegrand (α : E → E →L[ℝ] ℝ) (x : E) (t : ℝ)
    (hα : DifferentiableAt ℝ α (t • x)) :
    HasFDerivAt (fun y => α (t • y) y) (horizontalIntegrandDerivative α x t) x := by
  have hScale : HasFDerivAt (fun y : E => t • y) (t • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul t
  have h := hα.hasFDerivAt.comp x hScale
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at h
  have hEval := h.clm_apply (hasFDerivAt_id x)
  rw [ContinuousLinearMap.comp_id, add_comm] at hEval
  exact hEval

set_option backward.isDefEq.respectTransparency false in
private theorem horizontalIntegrandDerivative_continuousOn {S : Set E}
    {α : E → E →L[ℝ] ℝ} (hS : IsOpen S) (hα : ContDiffOn ℝ 1 α S)
    (hStar : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ S) :
    ContinuousOn (Function.uncurry (horizontalIntegrandDerivative α)) (S ×ˢ Icc (0 : ℝ) 1) := by
  let D := S ×ˢ Icc (0 : ℝ) 1
  let R (p : E × ℝ) : E := p.2 • p.1
  have hR : Continuous R := continuous_snd.smul continuous_fst
  have hMap : MapsTo R D S := fun p hp => hStar p.1 hp.1 p.2 hp.2
  have hEval : Continuous (fun p : E × ℝ => ContinuousLinearMap.apply ℝ ℝ p.1) :=
    (ContinuousLinearMap.apply ℝ ℝ).continuous.comp continuous_fst
  have hD := (hα.continuousOn_fderiv_of_isOpen hS le_rfl).comp hR.continuousOn hMap
  exact (hEval.continuousOn.clm_comp (continuous_snd.continuousOn.smul hD)).add
    (hα.continuousOn.comp hR.continuousOn hMap)

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem hasFDerivAt_radialOneFormIntegral {S : Set E} {α : E → E →L[ℝ] ℝ}
    (hS : IsOpen S) (hα : ContDiffOn ℝ 1 α S)
    (hStar : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ S)
    (hClosed : ∀ x ∈ S, ∀ u v, fderiv ℝ α x u v = fderiv ℝ α x v u)
    {x : E} (hx : x ∈ S) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, α (t • y) y) (α x) x := by
  let D := horizontalIntegrandDerivative α
  let P (x : E) (t : ℝ) := α (t • x) x
  have hRad : Continuous (fun p : E × ℝ => p.2 • p.1) := continuous_snd.smul continuous_fst
  have hMap : MapsTo (fun p : E × ℝ => p.2 • p.1) (S ×ˢ Icc (0 : ℝ) 1) S :=
    fun p hp => hStar p.1 hp.1 p.2 hp.2
  have hP : ContinuousOn (Function.uncurry P) (S ×ˢ Icc (0 : ℝ) 1) :=
    (hα.continuousOn.comp hRad.continuousOn hMap).clm_apply continuousOn_fst
  have hDiff (y : E) (hy : y ∈ S) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasFDerivAt (fun z => P z t) (D y t) y :=
    hasFDerivAt_horizontalIntegrand α y t
      ((hα.contDiffAt (hS.mem_nhds (hStar y hy t ht))).differentiableAt one_ne_zero)
  have hEq (y : E) (hy : y ∈ S) (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      fderiv ℝ (fun z => P z t) y = D y t :=
    (hDiff y hy t (by simpa only [uIcc_of_le zero_le_one] using ht)).fderiv
  have hDC := horizontalIntegrandDerivative_continuousOn hS hα hStar
  have hInt := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (hS.mem_nhds hx) (f := P) (a := 0) (b := 1) (𝕜 := ℝ)
    (by simpa only [uIcc_of_le zero_le_one] using hP)
    (fun t ht y hy => (hDiff y hy t (by simpa only [uIcc_of_le zero_le_one] using ht)).differentiableAt.differentiableWithinAt)
    (by
      rw [uIcc_of_le zero_le_one]
      exact hDC.congr (fun p hp => hEq p.1 hp.1 p.2 (by simpa only [uIcc_of_le zero_le_one] using hp.2)))
  have hIntegrals : (∫ t in (0 : ℝ)..1, fderiv ℝ (fun z => P z t) x) = ∫ t in (0 : ℝ)..1, D x t :=
    intervalIntegral.integral_congr fun t ht => hEq x hx t ht
  rw [hIntegrals] at hInt
  have hDCont : ContinuousOn (D x) (Icc (0 : ℝ) 1) := hDC.uncurry_left x hx
  suffices hDInt : (∫ t in (0 : ℝ)..1, D x t) = α x by
    rw [hDInt] at hInt
    exact hInt
  ext v
  rw [ContinuousLinearMap.intervalIntegral_apply (hDCont.intervalIntegrable_of_Icc zero_le_one) v]
  let B (t : ℝ) := t * α (t • x) v
  have hDeriv (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt B (D x t v) t := by
    have hY := hStar x hx t (by simpa only [uIcc_of_le zero_le_one] using ht)
    have hαD := (hα.contDiffAt (hS.mem_nhds hY)).differentiableAt one_ne_zero
    have hScale : HasDerivAt (fun t : ℝ => t • x) x t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const x
    have hEval := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t
      (hαD.hasFDerivAt.comp_hasDerivAt t hScale)
    have h : HasDerivAt B (1 * α (t • x) v + t * fderiv ℝ α (t • x) x v) t :=
      (hasDerivAt_id t).mul hEval
    have hValue : D x t v = 1 * α (t • x) v + t * fderiv ℝ α (t • x) x v := by
      simp only [D, horizontalIntegrandDerivative, _root_.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, _root_.smul_apply, smul_eq_mul, hClosed _ hY v x, one_mul,
        add_comm]
    exact hValue ▸ h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
    ((hDCont.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one)]
  simp [B]

/-- The horizontal derivative of the joint potential is the original
covector whenever its horizontal derivative is symmetric. -/
theorem hasFDerivAt_coordinateHorizontalOneFormPotential {θ : E × F → E →L[ℝ] ℝ}
    {S : Set E} {T : Set F} (hS : IsOpen S)
    (hθ : ContDiffOn ℝ 1 θ (S ×ˢ T)) (hStar : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ S)
    {q : F} (hq : q ∈ T)
    (hClosed : ∀ y ∈ S, ∀ u v,
      fderiv ℝ (fun x => θ (x, q)) y u v = fderiv ℝ (fun x => θ (x, q)) y v u)
    {x : E} (hx : x ∈ S) :
    HasFDerivAt (fun y => coordinateHorizontalOneFormPotential θ (y, q)) (θ (x, q)) x := by
  refine hasFDerivAt_radialOneFormIntegral hS ?_ hStar hClosed hx
  exact hθ.comp (contDiffOn_id.prodMk contDiffOn_const) (fun y hy => ⟨hy, hq⟩)

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On an open convex horizontal coordinate domain, a smooth horizontally
closed covector field has a jointly smooth potential for all parameters. -/
theorem exists_coordinateHorizontalPotentialOnConvex {θ : E × F → E →L[ℝ] ℝ}
    {S : Set E} {T : Set F} {b : E} (hS : IsOpen S) (hT : IsOpen T) (hConv : Convex ℝ S) (hb : b ∈ S)
    (hθ : ContDiffOn ℝ ∞ θ (S ×ˢ T))
    (hClosed : ∀ q ∈ T, ∀ x ∈ S, ∀ u v,
      fderiv ℝ (fun y => θ (y, q)) x u v = fderiv ℝ (fun y => θ (y, q)) x v u) :
    ∃ g : E × F → ℝ, ContDiffOn ℝ ∞ g (S ×ˢ T) ∧ ∀ q ∈ T, ∀ x ∈ S,
      HasFDerivAt (fun y => g (y, q)) (θ (x, q)) x := by
  let W := (fun x => x + b) ⁻¹' S
  let α (p : E × F) := θ (p.1 + b, p.2)
  let P (p : E × F) := (p.1 - b, p.2)
  let g := coordinateHorizontalOneFormPotential α ∘ P
  have hW : IsOpen W := hS.preimage (continuous_id.add continuous_const)
  have hα : ContDiffOn ℝ ∞ α (W ×ˢ T) :=
    hθ.comp ((contDiffOn_fst.add contDiffOn_const).prodMk contDiffOn_snd) (fun p hp => ⟨hp.1, hp.2⟩)
  have hStar (x : E) (hx : x ∈ W) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • x ∈ W := by
    change t • x + b ∈ S
    have hx' : x + b ∈ S := hx
    simpa only [add_sub_cancel_right, add_comm b] using hConv.add_smul_sub_mem hb hx' ht
  have hP : MapsTo P (S ×ˢ T) (W ×ˢ T) := by
    intro p hp
    change p.1 - b + b ∈ S ∧ p.2 ∈ T
    exact ⟨by simpa only [sub_add_cancel] using hp.1, hp.2⟩
  refine ⟨g, (coordinateHorizontalOneFormPotential_contDiffOn hW hT hα hStar).comp
    ((contDiffOn_fst.sub contDiffOn_const).prodMk contDiffOn_snd) hP, ?_⟩
  intro q hq x hx
  have hθq : ContDiffOn ℝ ∞ (fun z => θ (z, q)) S :=
    hθ.comp (contDiffOn_id.prodMk contDiffOn_const) (fun z hz => ⟨hz, hq⟩)
  have hSym (z : E) (hz : z ∈ W) (u v : E) :
      fderiv ℝ (fun w => α (w, q)) z u v = fderiv ℝ (fun w => α (w, q)) z v u := by
    have hD := ((hθq.contDiffAt (hS.mem_nhds (show z + b ∈ S from hz))).differentiableAt
      (by simp)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const b)
    have hEq : fderiv ℝ (fun w => α (w, q)) z = fderiv ℝ (fun w => θ (w, q)) (z + b) := by
      simpa only [α, Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hD.fderiv
    rw [hEq]
    exact hClosed q hq (z + b) hz u v
  have hX : x - b ∈ W := by change x - b + b ∈ S; rwa [sub_add_cancel]
  have hD := hasFDerivAt_coordinateHorizontalOneFormPotential hW (hα.of_le (by simp)) hStar hq hSym hX
  have h := hD.comp x ((hasFDerivAt_id x).sub_const b)
  simpa only [g, Function.comp_def, P, α, id_eq, sub_add_cancel, ContinuousLinearMap.comp_id] using h

end

end Uniruledness.AbelianCover
