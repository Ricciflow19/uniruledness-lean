import Uniruledness.AbelianCover.CoordinateGeodesicBentMetric
import Uniruledness.AbelianCover.ScaledStereographicEmbedding
import Uniruledness.AbelianCover.TorpedoCylindricalEnd

/-! The round end of the scaled torpedo in stereographic collar coordinates. -/

namespace Uniruledness.AbelianCover

open Matrix
open scoped ContDiff InnerProductSpace

noncomputable section

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev V (I : Type*) := I → ℝ
private abbrev Collar (I : Type*) := V (PUnit.{1} ⊕ I)
private abbrev PoleOrthogonal (v : E) := (ℝ ∙ v)ᗮ

private def torpedoStereographicParameters (A : E →L[ℝ] V K) (v : E)
    (e : V I →L[ℝ] PoleOrthogonal v) (ρ d : ℝ) (p : ℝ × V I) : ℝ × V K :=
  (p.1 / ρ + d, A (scaledStereographicEmbedding v (e p.2)))

/-- Parameterize the cap by signed distance along its cylindrical end
and by a stereographic chart on its unit sphere. -/
def torpedoStereographicCollarMap (A : E →L[ℝ] V K) (v : E)
    (e : V I →L[ℝ] PoleOrthogonal v) (ρ d : ℝ) (z : Collar I) : V K :=
  logarithmicPolarMap (torpedoStereographicParameters A v e ρ d (collarCoordinateComponents z))

omit [DecidableEq I] [DecidableEq K] in
theorem torpedoStereographicCollarMap_contDiff (A : E →L[ℝ] V K) {v : E} (hv : ‖v‖ = 1)
    (e : V I →L[ℝ] PoleOrthogonal v) (ρ d : ℝ) :
    ContDiff ℝ ∞ (torpedoStereographicCollarMap A v e ρ d) := by
  have hP : ContDiff ℝ ∞ (torpedoStereographicParameters A v e ρ d) :=
    ((contDiff_fst.div_const ρ).add contDiff_const).prodMk
      (A.contDiff.comp ((scaledStereographicEmbedding_contDiff hv).comp (e.contDiff.comp contDiff_snd)))
  have hLog : ContDiff ℝ ∞ (logarithmicPolarMap (I := K)) := contDiff_fst.exp.smul contDiff_snd
  have hC : ContDiff ℝ ∞ (collarCoordinateComponents (I := I) : Collar I → ℝ × V I) :=
    (collarCoordinateComponents (I := I)).contDiff
  exact hLog.comp (hP.comp hC)

omit [DecidableEq I] [DecidableEq K] in
private theorem torpedoStereographicCollarMap_fderiv (A : E →L[ℝ] V K) {v : E} (hv : ‖v‖ = 1)
    (e : V I →L[ℝ] PoleOrthogonal v) (ρ d : ℝ) (z w : Collar I) :
    let p := collarCoordinateComponents z
    let q := collarCoordinateComponents w
    let T := fderiv ℝ (scaledStereographicEmbedding v) (e p.2)
    fderiv ℝ (torpedoStereographicCollarMap A v e ρ d) z w =
      fderiv ℝ logarithmicPolarMap (torpedoStereographicParameters A v e ρ d p) (q.1 / ρ, A (T (e q.2))) := by
  intro p q T
  let X := ContinuousLinearMap.fst ℝ ℝ (V I)
  let Y := ContinuousLinearMap.snd ℝ ℝ (V I)
  have hRad : HasFDerivAt (fun y : ℝ × V I => y.1 / ρ + d) (ρ⁻¹ • X) p := by
    have hEq : (fun y : ℝ × V I => ρ⁻¹ • X y + d) = fun y => y.1 / ρ + d := by
      funext y
      change ρ⁻¹ * y.1 + d = y.1 / ρ + d
      rw [div_eq_mul_inv, mul_comm ρ⁻¹]
    rw [← hEq]
    exact (X.hasFDerivAt.const_smul (ρ⁻¹)).add_const d
  have hSphere : HasFDerivAt (scaledStereographicEmbedding v) T (e p.2) :=
    ((scaledStereographicEmbedding_contDiff hv).differentiable (by simp) (e p.2)).hasFDerivAt
  have hAng := A.hasFDerivAt.comp p (hSphere.comp p (e.comp Y).hasFDerivAt)
  have hParams := (hRad.prodMk hAng).comp z collarCoordinateComponents.hasFDerivAt
  have hPolar : Differentiable ℝ (logarithmicPolarMap (I := K)) :=
    (Real.differentiable_exp.comp differentiable_fst).smul differentiable_snd
  have h := ((hPolar _).hasFDerivAt.comp z hParams).fderiv
  change fderiv ℝ (torpedoStereographicCollarMap A v e ρ d) z = _ at h
  rw [h]
  change fderiv ℝ logarithmicPolarMap (torpedoStereographicParameters A v e ρ d p)
    (ρ⁻¹ * q.1, A (T (e q.2))) = _
  rw [div_eq_mul_inv, mul_comm (ρ⁻¹) q.1]

/-- Scaling the torpedo by ρ²/C gives the exact radius-ρ round cylinder
in the chosen stereographic coordinates. -/
theorem exists_torpedoStereographicCollar_pullback (A : E →L[ℝ] V K)
    (hA : ∀ u w, A u ⬝ᵥ A w = ⟪u, w⟫_ℝ) {v : E} (hv : ‖v‖ = 1)
    (e : V I →L[ℝ] PoleOrthogonal v) (he : ∀ x y, ⟪e x, e y⟫_ℝ = x ⬝ᵥ y) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ d : ℝ), 0 < ρ → ∀ (z : Collar I), 0 < (collarCoordinateComponents z).1 / ρ + d →
      coordinateMetricPullback (fun x => (ρ ^ 2 / C) • torpedoConformalMetric x)
        (torpedoStereographicCollarMap A v e ρ d) z =
      collarCoordinateMetric (fun _ x => ρ ^ 2 • conformalCoordinateMetric roundStereographicScale x) z := by
  obtain ⟨C, hC, hEnd⟩ := torpedoConformalMetric_logarithmicPolar_end (I := K)
  refine ⟨C, hC, ?_⟩
  intro ρ d hρ z ht
  let p := collarCoordinateComponents z
  let t := p.1 / ρ + d
  let ξ₀ := scaledStereographicEmbedding v (e p.2)
  let ξ := A ξ₀
  let T := fderiv ℝ (scaledStereographicEmbedding v) (e p.2)
  have hξ : ξ ⬝ᵥ ξ = 1 := by
    rw [show ξ = A ξ₀ from rfl, hA, real_inner_self_eq_norm_sq, scaledStereographicEmbedding_norm hv, one_pow]
  have hOrth (u : V I) : A (T (e u)) ⬝ᵥ ξ = 0 := by
    rw [dotProduct_comm, show ξ = A ξ₀ from rfl, hA]
    exact scaledStereographicEmbedding_fderiv_orthogonal hv (e p.2) (e u)
  have hNorm : ‖e p.2‖ ^ 2 = ∑ k, (p.2 k) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, he]
    simp only [dotProduct, pow_two]
  have hAngular (i j : I) : A (T (e (Pi.single i 1))) ⬝ᵥ A (T (e (Pi.single j 1))) =
      conformalCoordinateMetric roundStereographicScale p.2 i j := by
    rw [hA, show T = fderiv ℝ (scaledStereographicEmbedding v) (e p.2) from rfl,
      scaledStereographicEmbedding_fderiv_inner hv, he]
    change (4 / (‖e p.2‖ ^ 2 + 1) ^ 2) * ((Pi.single i 1 : V I) ⬝ᵥ Pi.single j 1) =
      (4 / (1 + ∑ k, (p.2 k) ^ 2) ^ 2) * (1 : Matrix I I ℝ) i j
    rw [hNorm, dotProduct_single_one, Matrix.one_apply, add_comm (∑ k, (p.2 k) ^ 2)]
    simp [Pi.single_apply, eq_comm]
  let g (x : V K) := (ρ ^ 2 / C) • torpedoConformalMetric x
  let F := torpedoStereographicCollarMap A v e ρ d
  have hPair (u w : Collar I) :
      fderiv ℝ F z u ⬝ᵥ (g (F z) *ᵥ fderiv ℝ F z w) =
        ρ ^ 2 * ((collarCoordinateComponents u).1 / ρ * ((collarCoordinateComponents w).1 / ρ) +
          A (T (e (collarCoordinateComponents u).2)) ⬝ᵥ A (T (e (collarCoordinateComponents w).2))) := by
    simp only [F, torpedoStereographicCollarMap_fderiv A hv e ρ d z]
    let a := (collarCoordinateComponents u).1 / ρ
    let b := (collarCoordinateComponents w).1 / ρ
    let u' := A (T (e (collarCoordinateComponents u).2))
    let w' := A (T (e (collarCoordinateComponents w).2))
    let U := fderiv ℝ logarithmicPolarMap (t, ξ) (a, u')
    let W := fderiv ℝ logarithmicPolarMap (t, ξ) (b, w')
    change U ⬝ᵥ (((ρ ^ 2 / C) • torpedoConformalMetric (logarithmicPolarMap (t, ξ))) *ᵥ W) = _
    rw [smul_mulVec, dotProduct_smul, hEnd t ξ ht hξ a b u' w' (hOrth _) (hOrth _)]
    change (ρ ^ 2 / C) * (C * (a * b + u' ⬝ᵥ w')) = ρ ^ 2 * (a * b + u' ⬝ᵥ w')
    rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']
  ext (i | i) (j | j)
  · cases i
    cases j
    rw [coordinateMetricPullback_apply, hPair, collarCoordinateComponents_single_normal]
    simp [collarCoordinateMetric, p]
    field_simp
  · cases i
    rw [coordinateMetricPullback_apply, hPair, collarCoordinateComponents_single_normal,
      collarCoordinateComponents_single_tangent]
    simp [collarCoordinateMetric]
  · cases j
    rw [coordinateMetricPullback_apply, hPair, collarCoordinateComponents_single_normal,
      collarCoordinateComponents_single_tangent]
    simp [collarCoordinateMetric]
  · rw [coordinateMetricPullback_apply, hPair, collarCoordinateComponents_single_tangent,
      collarCoordinateComponents_single_tangent]
    simp [collarCoordinateMetric, hAngular, p, smul_eq_mul]

end

end Uniruledness.AbelianCover
