import Mathlib.LinearAlgebra.Basis.Prod
import Uniruledness.AbelianCover.CoordinateOneFormWedge
import Uniruledness.AbelianCover.HermitianNormalDiskProfile

/-!
# The model normal curvature paired with a tangential form
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff Topology

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
  [IsScalarTower ℝ ℂ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

private abbrev P : X × ℂ →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ X ℂ

/-- The split frame puts the two oriented real normal vectors first. -/
def normalProductFrame {n : ℕ} (v : Fin n → X) : Fin (n + 2) → X × ℂ :=
  Fin.cons (0, 1) (Fin.cons (0, Complex.I) (fun i => (v i, 0)))

private def normalProductIndices (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n + 2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))

/-- The split frame is a real basis when its tangential part is a basis. -/
def normalProductBasis {n : ℕ} (b : Module.Basis (Fin n) ℝ X) :
    Module.Basis (Fin (n + 2)) ℝ (X × ℂ) :=
  ((Complex.basisOneI.prod b).map (LinearEquiv.prodComm ℝ ℂ X)).reindex (normalProductIndices n)

@[simp]
theorem normalProductBasis_coe {n : ℕ} (b : Module.Basis (Fin n) ℝ X) :
    (normalProductBasis b : Fin (n + 2) → X × ℂ) = normalProductFrame b := by
  let f := normalProductIndices n
  have h0 : f (Sum.inl 0) = 0 := Fin.ext rfl
  have h1 : f (Sum.inl 1) = (0 : Fin (n + 1)).succ := Fin.ext rfl
  have h2 (j : Fin n) : f (Sum.inr j) = j.succ.succ := Fin.ext (by simp [f, normalProductIndices])
  funext j
  refine Fin.cases ?_ (fun j' => Fin.cases ?_ (fun j'' => ?_) j') j
  · change normalProductBasis b 0 = (0, 1)
    rw [← h0]
    simp [normalProductBasis, f, Module.Basis.prod_apply]
  · change normalProductBasis b (0 : Fin (n + 1)).succ = (0, Complex.I)
    rw [← h1]
    simp [normalProductBasis, f, Module.Basis.prod_apply]
  · change normalProductBasis b j''.succ.succ = (b j'', 0)
    rw [← h2 j'']
    simp [normalProductBasis, f, Module.Basis.prod_apply]

/-- Pulling the constant-reference disk metric to a product pulls its
curvature back along the complex normal projection. -/
theorem scaledNormalDiskMetric_productCurvature (r : ℝ) (hr : 0 < r) (q : X × ℂ) :
    hermitianLineCurvature (fun z : X × ℂ => scaledNormalDiskMetric r hr z.2) q =
      (hermitianLineCurvature (scaledNormalDiskMetric r hr) q.2).compContinuousLinearMap
        (ContinuousLinearMap.snd ℝ X ℂ) := by
  obtain ⟨hSmooth, hPos⟩ := scaledNormalDiskMetric_contDiff_pos r hr
  have hM : ContDiffAt ℝ 2 (scaledNormalDiskMetric r hr) q.2 := (hSmooth.of_le (by simp)).contDiffAt
  have hMetric := hermitianLineCurvature_pullback
    (q := fun z : X × ℂ => scaledNormalDiskMetric r hr z.2) (P.analyticAt q)
    hM (hPos q.2) (g := fun _ : X × ℂ => 1)
    analyticAt_const one_ne_zero (Filter.Eventually.of_forall fun z => by simp)
  have hDiff : fderiv ℝ (P : X × ℂ → ℂ) q = ContinuousLinearMap.snd ℝ X ℂ :=
    ((ContinuousLinearMap.snd ℝ X ℂ).hasFDerivAt (x := q)).fderiv
  rw [hDiff] at hMetric
  exact hMetric

/-- On the split frame the model curvature wedge is the normal disk
coefficient times the tangential coefficient of the test form. -/
theorem scaledNormalDiskMetric_productCurvature_wedge {n : ℕ}
    (r : ℝ) (hr : 0 < r) (q : X × ℂ) (β : (X × ℂ) [⋀^Fin n]→L[ℝ] ℝ) (v : Fin n → X) :
    coordinateWedgeTwo (hermitianLineCurvature (fun z : X × ℂ => scaledNormalDiskMetric r hr z.2) q)
      β (normalProductFrame v) =
      hermitianLineCurvature (scaledNormalDiskMetric r hr) q.2 ![(1 : ℂ), Complex.I] *
        β (fun i => (v i, 0)) := by
  rw [scaledNormalDiskMetric_productCurvature]
  exact coordinateWedgeTwo_apply_normal_tangent (ContinuousLinearMap.snd ℝ X ℂ) _ β
    (0, 1) (0, Complex.I) (fun i => (v i, 0)) (fun _ => rfl)

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The model curvature wedge on the product tends to the integral of
the tangential restriction with the normal mass (-4π). -/
theorem scaledNormalDiskMetric_productCurvature_wedge_tendsto {n : ℕ}
    (μ : Measure X) [IsAddHaarMeasure μ] {β : X × ℂ → (X × ℂ) [⋀^Fin n]→L[ℝ] ℝ}
    (hβ : Continuous β) (hSupp : HasCompactSupport β) (v : Fin n → X) :
    Tendsto (fun r : ℝ => if hr : 0 < r then ∫ q : X × ℂ,
      coordinateWedgeTwo (hermitianLineCurvature (fun z : X × ℂ => scaledNormalDiskMetric r hr z.2) q)
        (β q) (normalProductFrame v) ∂μ.prod volume else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 ((∫ x, β (x, 0) (fun i => (v i, 0)) ∂μ) * (-4 * Real.pi))) := by
  let L := ContinuousAlternatingMap.apply ℝ (X × ℂ) ℝ (fun i => (v i, 0))
  let φ := L ∘ β
  have hφ : Continuous φ := L.continuous.comp hβ
  have hφK : HasCompactSupport φ := hSupp.comp_left (map_zero L)
  apply (scaledNormalDiskMetric_curvature_tendsto_of_hasCompactSupport μ φ hφ hφK).congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
  change 0 < r at hr
  rw [dite_eq_left hr, dite_eq_left hr]
  apply integral_congr_ae
  filter_upwards with q
  rw [scaledNormalDiskMetric_productCurvature_wedge, mul_comm]
  rfl

end

end Uniruledness.AbelianCover
