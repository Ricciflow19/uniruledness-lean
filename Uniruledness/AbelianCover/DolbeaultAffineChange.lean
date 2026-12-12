import Uniruledness.AbelianCover.SmoothDolbeaultOneData

/-!
# Changes of complex affine coordinates for a Dolbeault equation
-/

namespace Uniruledness.AbelianCover

open Complex Set Filter
open scoped ContDiff Topology

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

/-- The antiholomorphic differential is natural under holomorphic
changes of variables. -/
theorem antiHolomorphicFunctionDifferential_comp {f : F → ℂ} {t : E → F}
    {x : E} {A : E →L[ℂ] F}
    (hf : DifferentiableAt ℝ f (t x)) (ht : HasFDerivAt t A x) (v : E) :
    antiHolomorphicFunctionDifferential (f ∘ t) v x =
      antiHolomorphicFunctionDifferential f (A v) (t x) := by
  have h := (hf.hasFDerivAt.comp x (ht.restrictScalars ℝ)).fderiv
  unfold antiHolomorphicFunctionDifferential
  rw [h]
  change fderiv ℝ f (t x) (A v) + I * fderiv ℝ f (t x) (A (I • v)) = _
  rw [A.map_smul]

/-- The antiholomorphic differential commutes with a continuous
complex-linear change of coordinates. -/
theorem antiHolomorphicFunctionDifferential_comp_clm {f : F → ℂ} (A : E →L[ℂ] F)
    {x : E} (hf : DifferentiableAt ℝ f (A x)) (v : E) :
    antiHolomorphicFunctionDifferential (f ∘ A) v x =
      antiHolomorphicFunctionDifferential f (A v) (A x) :=
  antiHolomorphicFunctionDifferential_comp hf A.hasFDerivAt v

/-- Addition of differentiable data commutes with their
antiholomorphic differential. -/
theorem antiHolomorphicFunctionDifferential_add {f g : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    antiHolomorphicFunctionDifferential (f + g) v x =
      antiHolomorphicFunctionDifferential f v x + antiHolomorphicFunctionDifferential g v x := by
  simp only [antiHolomorphicFunctionDifferential, fderiv_add hf hg, add_apply]
  ring

private def pullbackCoefficient (A : E →L[ℂ] F) (v : F →ₛₗ[starRingEnd ℂ] ℂ) :
    E →ₛₗ[starRingEnd ℂ] ℂ where
  toFun x := v (A x)
  map_add' u w := by rw [A.map_add, v.map_add]
  map_smul' a w := by rw [A.map_smul, v.map_smulₛₗ]

set_option maxHeartbeats 4600000 in
set_option backward.isDefEq.respectTransparency false in
/-- A closed Dolbeault datum pulls back along a complex affine map. -/
def SmoothDolbeaultOneData.pullbackAffine {S : Set F} {T : Set E}
    (a : SmoothDolbeaultOneData S) (hS : IsOpen S) (A : E →L[ℂ] F) (b : F)
    (hMap : MapsTo (fun x => A x + b) T S) : SmoothDolbeaultOneData T where
  coeff x := pullbackCoefficient A (a.coeff (A x + b))
  smooth v := (a.smooth (A v)).comp (((A.restrictScalars ℝ).contDiff.add contDiff_const).contDiffOn) hMap
  closed x hx := by
    let t (x : E) := A x + b
    have ht : HasFDerivAt t A x := A.hasFDerivAt.add_const b
    have hf (v : E) : DifferentiableAt ℝ (fun y => a.coeff y (A v)) (t x) :=
      ((a.smooth (A v)).contDiffAt (hS.mem_nhds (hMap hx))).differentiableAt (by simp)
    intro u v
    change antiHolomorphicFunctionDifferential ((fun y => a.coeff y (A v)) ∘ t) u x =
      antiHolomorphicFunctionDifferential ((fun y => a.coeff y (A u)) ∘ t) v x
    rw [antiHolomorphicFunctionDifferential_comp (hf v) ht,
      antiHolomorphicFunctionDifferential_comp (hf u) ht, a.closed (t x) (hMap hx)]

@[simp]
theorem SmoothDolbeaultOneData.pullbackAffine_apply {S : Set F} {T : Set E}
    (a : SmoothDolbeaultOneData S) (hS : IsOpen S) (A : E →L[ℂ] F) (b : F)
    (hMap : MapsTo (fun x => A x + b) T S) (x v : E) :
    (a.pullbackAffine hS A b hMap).coeff x v = a.coeff (A x + b) (A v) := rfl

/-- Pullback of a smooth closed datum along a complex-linear map. -/
def SmoothDolbeaultOneData.pullbackLinear {S : Set F} {T : Set E}
    (a : SmoothDolbeaultOneData S) (hS : IsOpen S) (A : E →L[ℂ] F)
    (hMap : MapsTo A T S) : SmoothDolbeaultOneData T :=
  a.pullbackAffine hS A 0 (fun x hx => by simpa only [add_zero] using hMap hx)

@[simp]
theorem SmoothDolbeaultOneData.pullbackLinear_apply {S : Set F} {T : Set E}
    (a : SmoothDolbeaultOneData S) (hS : IsOpen S) (A : E →L[ℂ] F)
    (hMap : MapsTo A T S) (x v : E) :
    (a.pullbackLinear hS A hMap).coeff x v = a.coeff (A x) (A v) := by
  change a.coeff (A x + 0) (A v) = _
  rw [add_zero]

set_option maxHeartbeats 4600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Subtracting an antiholomorphic differential that is zero in
one direction preserves holomorphicity of all the coefficients
in that direction. -/
theorem SmoothDolbeaultOneData.subDifferential_preserves_holomorphicDirection {S : Set E}
    (a : SmoothDolbeaultOneData S) (hs : IsOpen S) {u : E → ℂ} (hu : ContDiffOn ℝ ∞ u S)
    {x : E} (hx : x ∈ S) {d v : E}
    (hCoeff : antiHolomorphicFunctionDifferential (fun y => a.coeff y v) d x = 0)
    (hPotential : ∀ᶠ y in 𝓝 x, antiHolomorphicFunctionDifferential u d y = 0) :
    antiHolomorphicFunctionDifferential (fun y => (a.subDifferential hs u hu).coeff y v) d x = 0 := by
  have hU : ContDiffAt ℝ 2 u x := ((hu.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).contDiffAt (hs.mem_nhds hx))
  have hD := ((a.smooth v).contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)
  simp only [SmoothDolbeaultOneData.subDifferential_apply]
  rw [antiHolomorphicFunctionDifferential_sub hD (antiHolomorphicFunctionDifferential_differentiableAt hU v),
    hCoeff, antiHolomorphicFunctionDifferential_comm hU d v]
  have hEq : antiHolomorphicFunctionDifferential u d =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := hPotential
  change 0 - (fderiv ℝ (antiHolomorphicFunctionDifferential u d) x v +
    I * fderiv ℝ (antiHolomorphicFunctionDifferential u d) x (I • v)) = 0
  rw [hEq.fderiv_eq]
  have hZero : fderiv ℝ (fun _ : E => (0 : ℂ)) x = 0 := fderiv_const_apply 0
  rw [hZero, zero_apply, zero_apply, mul_zero, add_zero, sub_self]

end

end Uniruledness.AbelianCover
