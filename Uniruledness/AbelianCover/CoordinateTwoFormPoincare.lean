import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The radial primitive of a closed coordinate two-form
-/

namespace Uniruledness.AbelianCover

open MeasureTheory Set Filter Metric ContinuousAlternatingMap
open scoped ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev Form (n : ℕ) := E [⋀^Fin n]→L[ℝ] ℝ
private abbrev Covector := E →L[ℝ] ℝ

attribute [local instance 1001] NormedAddCommGroup.toSeminormedAddCommGroup NormedSpace.toModule

local instance covectorOperatorTopology : TopologicalSpace (E →L[ℝ] Covector (E := E)) :=
  ContinuousLinearMap.topologicalSpace

local instance covectorOperatorNorm : NormedAddCommGroup (E →L[ℝ] Covector (E := E)) :=
  ContinuousLinearMap.toNormedAddCommGroup

def coordinateTwoFormInsert : Form (E := E) 2 →L[ℝ] E →L[ℝ] Covector (E := E) :=
  let L := (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm
  (ContinuousLinearMap.compL ℝ E (Form (E := E) 1) (Covector (E := E))
    L.toContinuousLinearEquiv.toContinuousLinearMap).comp curryLeftLI.toContinuousLinearMap

theorem coordinateTwoFormInsert_apply (η : Form (E := E) 2) (u v : E) :
    coordinateTwoFormInsert η u v = η ![u, v] := by
  change (η.curryLeft u) (fun _ => v) = _
  rw [curryLeft_apply_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

private def radialTwoFormIntegrand (η : E → Form (E := E) 2) (x : E) (t : ℝ) :
    Covector (E := E) :=
  t • coordinateTwoFormInsert (η (t • x)) x

/-- The covector obtained by integrating the contraction along radial segments. -/
def radialTwoFormPrimitive (η : E → Form (E := E) 2) (x : E) : Covector (E := E) :=
  ∫ t in (0 : ℝ)..1, radialTwoFormIntegrand η x t

private theorem radialTwoFormIntegrand_contDiffOn {U : Set E} {r : ℕ∞}
    {η : E → Form (E := E) 2} (hη : ContDiffOn ℝ r η U)
    (hStar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) :
    ContDiffOn ℝ r (Function.uncurry (radialTwoFormIntegrand η)) (U ×ˢ Icc (0 : ℝ) 1) := by
  have hRadial : ContDiffOn ℝ r (fun p : E × ℝ => p.2 • p.1) (U ×ˢ Icc (0 : ℝ) 1) :=
    contDiffOn_snd.smul contDiffOn_fst
  have hMap : MapsTo (fun p : E × ℝ => p.2 • p.1) (U ×ˢ Icc (0 : ℝ) 1) U :=
    fun p hp => hStar p.1 hp.1 p.2 hp.2
  let L := coordinateTwoFormInsert (E := E)
  have hInsert : ContDiffOn ℝ r (fun p : E × ℝ => coordinateTwoFormInsert (η (p.2 • p.1)))
      (U ×ˢ Icc (0 : ℝ) 1) := by
    change ContDiffOn ℝ r (L ∘ η ∘ fun p : E × ℝ => p.2 • p.1) _
    exact L.contDiff.comp_contDiffOn (hη.comp hRadial hMap)
  exact contDiffOn_snd.smul (hInsert.clm_apply contDiffOn_fst)

/-- The radial primitive is smooth on an open set containing each of its radial segments. -/
theorem radialTwoFormPrimitive_contDiffOn {U : Set E} {r : ℕ∞}
    {η : E → Form (E := E) 2} (hU : IsOpen U) (hη : ContDiffOn ℝ r η U)
    (hStar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) :
    ContDiffOn ℝ r (radialTwoFormPrimitive η) U := by
  apply ContDiffOn.parametric_intervalIntegral hU
  rw [uIcc_of_le zero_le_one]
  exact radialTwoFormIntegrand_contDiffOn hη hStar

theorem coordinateTwoForm_swap (η : Form (E := E) 2) (u v : E) :
    η ![v, u] = -η ![u, v] := by
  have h : ![v, u] = ![u, v] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact η.toAlternatingMap.map_swap _ Fin.zero_ne_one

theorem coordinateTwoForm_closed_fderiv (η : E → Form (E := E) 2) (x u v z : E)
    (hDiff : DifferentiableAt ℝ η x) (hClosed : extDeriv η x = 0) :
    fderiv ℝ η x u ![z, v] - fderiv ℝ η x v ![z, u] = fderiv ℝ η x z ![u, v] := by
  have h := congrArg (fun η : Form (E := E) 3 => η ![z, u, v]) hClosed
  have h0 : (0 : Fin 3).removeNth ![z, u, v] = ![u, v] := by
    funext i
    fin_cases i <;> rfl
  have h1 : (1 : Fin 3).removeNth ![z, u, v] = ![z, v] := by
    funext i
    fin_cases i <;> rfl
  have h2 : (2 : Fin 3).removeNth ![z, u, v] = ![z, u] := by
    funext i
    fin_cases i <;> rfl
  change extDeriv η x ![z, u, v] = 0 at h
  rw [extDeriv_apply hDiff, Fin.sum_univ_three, h0, h1, h2] at h
  simp [fderiv_continuousAlternatingMap_apply_const_apply hDiff] at h
  linarith

private def radialTwoFormIntegrandDerivative (η : E → Form (E := E) 2) (x : E) (t : ℝ) :
    E →L[ℝ] Covector (E := E) :=
  t • ((ContinuousLinearMap.apply ℝ (Covector (E := E)) x).comp
    (coordinateTwoFormInsert.comp (t • fderiv ℝ η (t • x))) + coordinateTwoFormInsert (η (t • x)))

private theorem radialTwoFormIntegrand_hasFDerivAt (η : E → Form (E := E) 2) (x : E) (t : ℝ)
    (hη : DifferentiableAt ℝ η (t • x)) :
    HasFDerivAt (fun y => radialTwoFormIntegrand η y t)
      (radialTwoFormIntegrandDerivative η x t) x := by
  have hScale : HasFDerivAt (fun y : E => t • y) (t • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul t
  have hRadial := hη.hasFDerivAt.comp x hScale
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at hRadial
  have hInsert := (coordinateTwoFormInsert (E := E)).hasFDerivAt.comp x hRadial
  have h := (hInsert.clm_apply (hasFDerivAt_id x)).const_smul t
  rw [ContinuousLinearMap.comp_id, add_comm] at h
  change HasFDerivAt (fun y => radialTwoFormIntegrand η y t) _ x at h
  convert h using 1
  ext u v
  rfl

private theorem radialTwoFormIntegrandDerivative_continuousOn {U : Set E}
    {η : E → Form (E := E) 2} (hU : IsOpen U) (hη : ContDiffOn ℝ 1 η U)
    (hStar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) :
    ContinuousOn (Function.uncurry (radialTwoFormIntegrandDerivative η))
      (U ×ˢ Icc (0 : ℝ) 1) := by
  let L := coordinateTwoFormInsert (E := E)
  let rad (p : E × ℝ) := p.2 • p.1
  have hRad : Continuous rad := continuous_snd.smul continuous_fst
  have hMap : MapsTo rad (U ×ˢ Icc (0 : ℝ) 1) U := fun p hp => hStar p.1 hp.1 p.2 hp.2
  have hValue : ContinuousOn (fun p : E × ℝ => L (η (rad p))) (U ×ˢ Icc (0 : ℝ) 1) :=
    L.continuous.comp_continuousOn (hη.continuousOn.comp hRad.continuousOn hMap)
  have hDeriv : ContinuousOn (fun p : E × ℝ => p.2 • fderiv ℝ η (rad p))
      (U ×ˢ Icc (0 : ℝ) 1) := continuous_snd.continuousOn.smul
    ((hη.continuousOn_fderiv_of_isOpen hU le_rfl).comp hRad.continuousOn hMap)
  have hEval : Continuous (fun p : E × ℝ => ContinuousLinearMap.apply ℝ (Covector (E := E)) p.1) :=
    (ContinuousLinearMap.apply ℝ (Covector (E := E))).continuous.comp continuous_fst
  exact continuous_snd.continuousOn.smul
    ((hEval.continuousOn.clm_comp (continuousOn_const.clm_comp hDeriv :
      ContinuousOn (fun p : E × ℝ => L.comp (p.2 • fderiv ℝ η (rad p))) _)).add hValue)

private theorem radialTwoFormPrimitive_hasFDerivAt {U : Set E}
    {η : E → Form (E := E) 2} (hU : IsOpen U) (hη : ContDiffOn ℝ 1 η U)
    (hStar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) {x : E} (hx : x ∈ U) :
    HasFDerivAt (radialTwoFormPrimitive η)
      (∫ t in (0 : ℝ)..1, radialTwoFormIntegrandDerivative η x t) x := by
  have hDiff (y : E) (hy : y ∈ U) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasFDerivAt (fun z => radialTwoFormIntegrand η z t)
        (radialTwoFormIntegrandDerivative η y t) y :=
    radialTwoFormIntegrand_hasFDerivAt η y t
      ((hη.contDiffAt (hU.mem_nhds (hStar y hy t ht))).differentiableAt one_ne_zero)
  have hCont (y : E) (hy : y ∈ U) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      fderiv ℝ (fun z => radialTwoFormIntegrand η z t) y = radialTwoFormIntegrandDerivative η y t :=
    (hDiff y hy t ht).fderiv
  have h := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (hU.mem_nhds hx) (a := 0) (b := 1) (f := radialTwoFormIntegrand η) (𝕜 := ℝ)
    (by rw [uIcc_of_le zero_le_one]; exact (radialTwoFormIntegrand_contDiffOn hη hStar).continuousOn)
    (fun t ht y hy => (hDiff y hy t (by simpa only [uIcc_of_le zero_le_one] using ht)).differentiableAt.differentiableWithinAt)
    (by
      rw [uIcc_of_le zero_le_one]
      exact (radialTwoFormIntegrandDerivative_continuousOn hU hη hStar).congr
        (fun p hp => hCont p.1 hp.1 p.2 hp.2))
  have hEq : (∫ t in (0 : ℝ)..1, fderiv ℝ (fun z => radialTwoFormIntegrand η z t) x) =
      ∫ t in (0 : ℝ)..1, radialTwoFormIntegrandDerivative η x t := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact hCont x hx t (by simpa only [uIcc_of_le zero_le_one] using ht)
  exact hEq ▸ h

theorem extDeriv_covector_apply (θ : E → Covector (E := E))
    {D : E →L[ℝ] Covector (E := E)} {x : E} (hθ : HasFDerivAt θ D x) (u v : E) :
    extDeriv (fun y => ofSubsingleton ℝ E ℝ 0 (θ y)) x ![u, v] = D u v - D v u := by
  let L := (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have h := L.hasFDerivAt.comp x hθ
  change HasFDerivAt (fun y => ofSubsingleton ℝ E ℝ 0 (θ y)) _ x at h
  have h0 : (0 : Fin 2).removeNth ![u, v] = fun _ => v := by
    funext i
    fin_cases i
    rfl
  have h1 : (1 : Fin 2).removeNth ![u, v] = fun _ => u := by
    funext i
    fin_cases i
    rfl
  rw [extDeriv, h.fderiv, alternatizeUncurryFin_apply, Fin.sum_univ_two, h0, h1]
  change (-1 : ℤ) ^ (0 : ℕ) • D u v + (-1 : ℤ) ^ (1 : ℕ) • D v u = D u v - D v u
  simp [sub_eq_add_neg]

private theorem radialTwoFormIntegrandDerivative_apply (η : E → Form (E := E) 2)
    (x u v : E) (t : ℝ) :
    radialTwoFormIntegrandDerivative η x t u v =
      t ^ 2 * fderiv ℝ η (t • x) u ![x, v] + t * η (t • x) ![u, v] := by
  simp only [radialTwoFormIntegrandDerivative, _root_.smul_apply,
    _root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    map_smul, coordinateTwoFormInsert_apply, smul_eq_mul]
  ring

/-- A differentiable closed two-form on an open set containing its radial segments
is the exterior derivative of its radial primitive. -/
theorem extDeriv_radialTwoFormPrimitive_eqOn {U : Set E}
    {η : E → Form (E := E) 2} (hU : IsOpen U) (hη : ContDiffOn ℝ 1 η U)
    (hStar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U)
    (hClosed : ∀ x ∈ U, extDeriv η x = 0) :
    EqOn (extDeriv (fun x => ofSubsingleton ℝ E ℝ 0 (radialTwoFormPrimitive η x))) η U := by
  intro x hx
  ext w
  let u := w 0
  let v := w 1
  have hw : w = ![u, v] := by
    funext i
    fin_cases i <;> rfl
  rw [hw, extDeriv_covector_apply _ (radialTwoFormPrimitive_hasFDerivAt hU hη hStar hx)]
  let D := radialTwoFormIntegrandDerivative η x
  have hDC : ContinuousOn D (Icc (0 : ℝ) 1) :=
    (radialTwoFormIntegrandDerivative_continuousOn hU hη hStar).uncurry_left x hx
  have hDI : IntervalIntegrable D volume 0 1 := hDC.intervalIntegrable_of_Icc zero_le_one
  have hEval (y : E) : IntervalIntegrable (fun t => D t y) volume 0 1 :=
    (hDC.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hEval₂ (y z : E) : IntervalIntegrable (fun t => D t y z) volume 0 1 :=
    ((hDC.clm_apply continuousOn_const).clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  change (∫ t in (0 : ℝ)..1, D t) u v - (∫ t in (0 : ℝ)..1, D t) v u = _
  rw [ContinuousLinearMap.intervalIntegral_apply hDI u, ContinuousLinearMap.intervalIntegral_apply hDI v,
    ContinuousLinearMap.intervalIntegral_apply (hEval u) v, ContinuousLinearMap.intervalIntegral_apply (hEval v) u,
    ← intervalIntegral.integral_sub (hEval₂ u v) (hEval₂ v u)]
  let F (t : ℝ) := t ^ 2 * η (t • x) ![u, v]
  have hDeriv (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt F (D t u v - D t v u) t := by
    have htx := hStar x hx t (by simpa only [uIcc_of_le zero_le_one] using ht)
    have hDiff := (hη.contDiffAt (hU.mem_nhds htx)).differentiableAt one_ne_zero
    let L := ContinuousAlternatingMap.apply ℝ E ℝ ![u, v]
    have hVal := (L.hasFDerivAt.comp (t • x) hDiff.hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const x)
    have hFTC := ((hasDerivAt_id t).pow 2).mul hVal
    change HasDerivAt F _ t at hFTC
    convert hFTC using 1
    simp only [D, radialTwoFormIntegrandDerivative_apply, coordinateTwoForm_swap (η (t • x)) u v,
      id_eq, one_smul, ContinuousLinearMap.comp_apply]
    change _ = 2 * t ^ (2 - 1) * 1 * η (t • x) ![u, v] + t ^ 2 * fderiv ℝ η (t • x) x ![u, v]
    have hD := coordinateTwoForm_closed_fderiv η (t • x) u v x hDiff (hClosed _ htx)
    rw [show (2 - 1 : ℕ) = 1 by decide, pow_one]
    linear_combination t ^ 2 * hD
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv ((hEval₂ u v).sub (hEval₂ v u))]
  simp [F]

theorem extDeriv_translate {n : ℕ} (β : E → Form (E := E) n) (a z : E)
    (hβ : DifferentiableAt ℝ β (z + a)) :
    extDeriv (fun y => β (y + a)) z = extDeriv β (z + a) := by
  have hF : ContDiffAt ℝ 2 (fun y : E => y + a) z :=
    (contDiff_id.add contDiff_const).contDiffAt
  have h := extDeriv_pullback (f := fun y : E => y + a) hβ hF (by simp)
  have hId (y : E) : fderiv ℝ (fun y : E => y + a) y = ContinuousLinearMap.id ℝ E :=
    ((hasFDerivAt_id y).add_const a).fderiv
  have hComp {k : ℕ} (γ : Form (E := E) k) :
      γ.compContinuousLinearMap (ContinuousLinearMap.id ℝ E) = γ := by
    ext v
    rfl
  simpa only [hId, hComp] using h

/-- Every smooth closed coordinate two-form admits a smooth local primitive.
A smooth cutoff extends that primitive to the model space without changing its
exterior derivative on a neighborhood of the given point. -/
theorem exists_smooth_localPrimitive_of_closedTwoForm [HasContDiffBump E]
    {U : Set E} (hU : IsOpen U) (η : E → Form (E := E) 2) (hη : ContDiffOn ℝ ∞ η U)
    (hClosed : ∀ y ∈ U, extDeriv η y = 0) (x : E) (hx : x ∈ U) :
    ∃ θ : E → Covector (E := E), ContDiff ℝ ∞ θ ∧
      η =ᶠ[𝓝 x] extDeriv (fun y => ofSubsingleton ℝ E ℝ 0 (θ y)) := by
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hU x hx
  let V := ball (0 : E) r
  let η₀ (z : E) := η (z + x)
  have hTo : MapsTo (fun z : E => z + x) V U := by
    intro z hz
    apply hBall
    simpa [V, mem_ball, dist_eq_norm] using hz
  have hη₀ : ContDiffOn ℝ ∞ η₀ V :=
    hη.comp (contDiff_id.add contDiff_const).contDiffOn hTo
  have hClosed₀ (z : E) (hz : z ∈ V) : extDeriv η₀ z = 0 := by
    rw [extDeriv_translate η x z ((hη.contDiffAt (hU.mem_nhds (hTo hz))).differentiableAt (by simp))]
    exact hClosed (z + x) (hTo hz)
  have hStar (z : E) (hz : z ∈ V) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • z ∈ V := by
    simpa only [V, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      using (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (by simpa [V] using hz)
  let θ₀ := radialTwoFormPrimitive η₀
  have hθ₀ : ContDiffOn ℝ ∞ θ₀ V := radialTwoFormPrimitive_contDiffOn isOpen_ball hη₀ hStar
  have hExact := extDeriv_radialTwoFormPrimitive_eqOn isOpen_ball (hη₀.of_le (by simp)) hStar hClosed₀
  let b : ContDiffBump (0 : E) := ⟨r / 3, 2 * r / 3, by linarith, by linarith⟩
  let θ₁ (z : E) := b z • θ₀ z
  have hθ₁ : ContDiff ℝ ∞ θ₁ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ V
    · exact b.contDiff.contDiffAt.smul (hθ₀.contDiffAt (isOpen_ball.mem_nhds hz))
    · have hNot : z ∉ tsupport (b : E → ℝ) := by
        rw [b.tsupport_eq]
        exact fun h => hz ((closedBall_subset_ball (by show 2 * r / 3 < r; linarith)) h)
      apply (contDiffAt_const (c := (0 : Covector (E := E)))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hNot] with y hy
      change b y = 0 at hy
      simp [θ₁, hy]
  let β (z : E) : Form (E := E) 1 := ofSubsingleton ℝ E ℝ 0 (θ₁ z)
  have hβ : ContDiff ℝ ∞ β := by
    let L := (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
    exact L.contDiff.comp hθ₁
  have hNear₀ : η₀ =ᶠ[𝓝 (0 : E)] extDeriv β := by
    filter_upwards [isOpen_ball.eventually_mem (mem_ball_self hr : (0 : E) ∈ V),
      isOpen_ball.eventually_mem (mem_ball_self b.rIn_pos : (0 : E) ∈ ball 0 b.rIn)] with z hz hb
    have hEq : β =ᶠ[𝓝 z] fun y => ofSubsingleton ℝ E ℝ 0 (θ₀ y) := by
      filter_upwards [b.eventuallyEq_one_of_mem_ball hb] with y hy
      change b y = 1 at hy
      simp [β, θ₁, hy]
    exact (hEq.extDeriv_eq.trans (hExact hz)).symm
  let θ (y : E) := θ₁ (y - x)
  refine ⟨θ, hθ₁.comp (contDiff_id.sub contDiff_const), ?_⟩
  have hShift : Tendsto (fun y : E => y - x) (𝓝 x) (𝓝 0) := by
    have hc : ContinuousAt (fun y : E => y - x) x := (continuous_id.sub continuous_const).continuousAt
    change Tendsto (fun y : E => y - x) (𝓝 x) (𝓝 (x - x)) at hc
    rwa [sub_self] at hc
  filter_upwards [hShift.eventually hNear₀] with y hy
  change η (y - x + x) = extDeriv β (y - x) at hy
  change η y = extDeriv (fun z => β (z - x)) y
  rw [sub_eq_add_neg] at hy
  simp only [sub_eq_add_neg]
  rw [extDeriv_translate β (-x) y (hβ.differentiable (by simp) (y + -x))]
  simpa using hy

end

end Uniruledness.AbelianCover
