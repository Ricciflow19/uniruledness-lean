import Uniruledness.AbelianCover.AnnularCauchyLaurentCoefficients
import Uniruledness.AbelianCover.ComplexParametricCircleIntegral
import Uniruledness.AbelianCover.ComplexCoordinateRegularity

/-!
# Holomorphic dependence of an individual Laurent coefficient
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set
open scoped ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Contour coefficients only depend on the values on their circle. -/
theorem annularLaurentCoefficient_congr {f g : ℂ → E} {r : ℝ} (hr : 0 ≤ r) (m : ℤ)
    (h : EqOn f g (sphere 0 r)) :
    annularLaurentCoefficient f r m = annularLaurentCoefficient g r m := by
  unfold annularLaurentCoefficient
  congr 1
  exact circleIntegral.integral_congr hr (fun z hz => congrArg (fun v : E => z ^ (-m - 1) • v) (h hz))

variable [CompleteSpace E]

private abbrev punctured : Set ℂ := {z | z ≠ 0}

set_option maxHeartbeats 4900000 in
/-- A contour coefficient of a holomorphic family is holomorphic in
all its parameters. -/
theorem annularLaurentCoefficient_parametric_differentiableOn_of_circle_subset
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {B : Set H} (hB : IsOpen B)
    {S : Set ℂ} {r : ℝ} (hCircle : sphere 0 r ⊆ S)
    {f : H × ℂ → E} (hf : DifferentiableOn ℂ f (B ×ˢ S))
    (hSmooth : ContDiffOn ℝ 1 f (B ×ˢ S)) (hr : 0 < r) (m : ℤ) :
    DifferentiableOn ℂ (fun b => annularLaurentCoefficient (fun z => f (b, z)) r m) B := by
  let F (b : H) (z : ℂ) := z ^ (-m - 1) • f (b, z)
  have hNonzero {z : ℂ} (hz : z ∈ sphere (0 : ℂ) r) : z ≠ 0 := by
    rintro rfl
    have h : (0 : ℝ) = r := by simpa using hz
    exact hr.ne' h.symm
  have hK : ContDiffOn ℝ 1 (fun p : H × ℂ => p.2 ^ (-m - 1)) (B ×ˢ sphere 0 r) := by
    intro p hp
    have ha : AnalyticAt ℂ (fun z : ℂ => z ^ (-m - 1)) p.2 :=
      (analyticAt_id (𝕜 := ℂ) (z := p.2)).zpow (hNonzero hp.2)
    have hc : ContDiffAt ℝ 1 (fun z : ℂ => z ^ (-m - 1)) p.2 :=
      (ha.restrictScalars (𝕜 := ℝ)).contDiffAt
    exact hc.comp_contDiffWithinAt p contDiff_snd.contDiffWithinAt
  have hF : ContDiffOn ℝ 1 F.uncurry (B ×ˢ sphere 0 r) :=
    hK.smul (hSmooth.mono (fun _ hp => ⟨hp.1, hCircle hp.2⟩))
  have hFD (z : ℂ) (hz : z ∈ sphere 0 r) : DifferentiableOn ℂ (fun b => F b z) B := by
    have h := hf.comp (f := fun b : H => (b, z))
      (differentiable_id.prodMk (differentiable_const z)).differentiableOn
      (fun _ hb => ⟨hb, hCircle hz⟩)
    exact h.const_smul _
  intro b hb
  change DifferentiableWithinAt ℂ
    (fun y => (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, r), F y z) B b
  exact ((differentiableAt_complex_parametric_circleIntegral hB hb hr.le (fun _ hz => hz)
    hF hFD).const_smul (2 * Real.pi * I : ℂ)⁻¹).differentiableWithinAt

/-- A Laurent coefficient of a holomorphic family on the punctured
plane is holomorphic in all its parameters. -/
theorem annularLaurentCoefficient_parametric_differentiableOn
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {B : Set H} (hB : IsOpen B)
    {f : H × ℂ → E} (hf : DifferentiableOn ℂ f (B ×ˢ punctured))
    (hSmooth : ContDiffOn ℝ 1 f (B ×ˢ punctured)) {r : ℝ} (hr : 0 < r) (m : ℤ) :
    DifferentiableOn ℂ (fun b => annularLaurentCoefficient (fun z => f (b, z)) r m) B := by
  apply annularLaurentCoefficient_parametric_differentiableOn_of_circle_subset hB _ hf hSmooth hr m
  intro z hz h
  subst z
  have he : (0 : ℝ) = r := by simpa using mem_sphere_iff_norm.mp hz
  exact hr.ne' he.symm

private abbrev V (n : ℕ) := Fin n → ℂ

private def coordinateUpdateContinuousLinearMap {n : ℕ} (i : Fin n) : V n × ℂ →L[ℂ] V n :=
  ContinuousLinearMap.pi fun j =>
    if j = i then ContinuousLinearMap.snd ℂ (V n) ℂ
    else (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ (V n) ℂ)

private theorem coordinateUpdateContinuousLinearMap_apply {n : ℕ} (i : Fin n) (p : V n × ℂ) :
    coordinateUpdateContinuousLinearMap i p = Function.update p.1 i p.2 := by
  funext j
  by_cases hj : j = i <;> simp [coordinateUpdateContinuousLinearMap, hj, Function.update]

/-- A slice varying just one complex coordinate is holomorphic. -/
theorem differentiable_coordinate_update {n : ℕ} (i : Fin n) (x : V n) :
    Differentiable ℂ (Function.update x i) := by
  simpa only [Function.comp_def, id_eq, coordinateUpdateContinuousLinearMap_apply] using
    (coordinateUpdateContinuousLinearMap i).differentiable.comp
      ((differentiable_const x).prodMk differentiable_id)

/-- Extracting a Laurent coefficient in one of finitely many coordinates
preserves holomorphicity in the remaining parameters. -/
theorem coordinateLaurentCoefficient_differentiableOn_of_circle_subset {n : ℕ} (i : Fin n)
    {B S : Set (V n)} (hB : IsOpen B) (hS : IsOpen S) {f : V n → E}
    (hf : DifferentiableOn ℂ f S)
    {A : Set ℂ} {r : ℝ} (hCircle : sphere 0 r ⊆ A)
    (hUpdate : ∀ x ∈ B, ∀ z ∈ A, Function.update x i z ∈ S)
    (hr : 0 < r) (m : ℤ) :
    DifferentiableOn ℂ
      (fun x => annularLaurentCoefficient (fun z => f (Function.update x i z)) r m) B := by
  let L := coordinateUpdateContinuousLinearMap i
  have hMap : MapsTo L (B ×ˢ A) S := by
    intro p hp
    rw [coordinateUpdateContinuousLinearMap_apply]
    exact hUpdate p.1 hp.1 p.2 hp.2
  have hh : DifferentiableOn ℂ (f ∘ L) (B ×ˢ A) :=
    hf.comp L.differentiable.differentiableOn hMap
  have hSmooth : ContDiffOn ℝ 1 (f ∘ L) (B ×ˢ A) :=
    ((contDiffOn_real_of_complexDifferentiableOn hS hf).of_le (by simp)).comp
      (L.restrictScalars ℝ).contDiff.contDiffOn hMap
  simpa only [Function.comp_apply, L, coordinateUpdateContinuousLinearMap_apply] using
    annularLaurentCoefficient_parametric_differentiableOn_of_circle_subset hB hCircle hh hSmooth hr m

/-- Laurent coefficient extraction on a punctured coordinate
preserves holomorphicity in the other coordinates. -/
theorem coordinateLaurentCoefficient_differentiableOn {n : ℕ} (i : Fin n)
    {B S : Set (V n)} (hB : IsOpen B) (hS : IsOpen S) {f : V n → E}
    (hf : DifferentiableOn ℂ f S)
    (hUpdate : ∀ x ∈ B, ∀ z : ℂ, z ≠ 0 → Function.update x i z ∈ S)
    {r : ℝ} (hr : 0 < r) (m : ℤ) :
    DifferentiableOn ℂ
      (fun x => annularLaurentCoefficient (fun z => f (Function.update x i z)) r m) B := by
  apply coordinateLaurentCoefficient_differentiableOn_of_circle_subset i hB hS hf
    (A := punctured) _ hUpdate hr m
  intro z hz h
  subst z
  have he : (0 : ℝ) = r := by simpa using mem_sphere_iff_norm.mp hz
  exact hr.ne' he.symm

end

end Uniruledness.AbelianCover
