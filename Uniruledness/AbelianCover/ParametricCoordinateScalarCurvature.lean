import Uniruledness.AbelianCover.CoordinateMetricRegularity
import Uniruledness.AbelianCover.PositiveScalarCurvatureChartGluing
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Continuity of scalar curvature in a smooth family of coordinate metrics
-/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped BigOperators ContDiff Topology

noncomputable section

variable {I X : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup X] [NormedSpace ℝ X]

private abbrev V := I → ℝ

private theorem coordinatePartial_family_fderiv (f : X → V (I := I) → ℝ) (p : X × V (I := I))
    (i : I) (hf : DifferentiableAt ℝ (Function.uncurry f) p) :
    coordinatePartial (f p.1) p.2 i = fderiv ℝ (Function.uncurry f) p (0, Pi.single i 1) := by
  let A := ContinuousLinearMap.inr ℝ X (V (I := I))
  have hIn : HasFDerivAt (fun y : V (I := I) => (p.1, y)) A p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have h := (hf.hasFDerivAt.comp p.2 hIn).fderiv
  change fderiv ℝ (f p.1) p.2 = _ at h
  rw [coordinatePartial, h]
  rfl

private theorem coordinatePartial_family_contDiffAt (f : X → V (I := I) → ℝ)
    (p : X × V (I := I)) (i : I) {n : ℕ}
    (hf : ContDiffAt ℝ ((n : ℕ∞ω) + 1) (Function.uncurry f) p) :
    ContDiffAt ℝ (n : ℕ∞ω) (fun z => coordinatePartial (f z.1) z.2 i) p := by
  have hAt : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ((n : ℕ∞ω) + 1) (Function.uncurry f) z :=
    hf.eventually (by simp)
  have hD : ContDiffAt ℝ (n : ℕ∞ω)
      (fun z => fderiv ℝ (Function.uncurry f) z (0, Pi.single i 1)) p :=
    hf.fderiv_right_succ.clm_apply contDiffAt_const
  exact hD.congr_of_eventuallyEq (hAt.mono fun z hz => coordinatePartial_family_fderiv f z i
    (hz.differentiableAt (by simp)))

private theorem coordinatePartial_family_contDiffAt_zero (f : X → V (I := I) → ℝ)
    (p : X × V (I := I)) (i : I) (hf : ContDiffAt ℝ 1 (Function.uncurry f) p) :
    ContDiffAt ℝ 0 (fun z => coordinatePartial (f z.1) z.2 i) p := by
  simpa only [Nat.cast_zero, zero_add] using
    coordinatePartial_family_contDiffAt f p i (n := 0) (by simpa only [Nat.cast_zero, zero_add])

/-- The Christoffel symbols of a jointly twice continuously differentiable
family of coordinate metrics are jointly continuously differentiable. -/
theorem coordinateChristoffel_family_contDiffAt
    (g : X → V (I := I) → Matrix I I ℝ) (p : X × V (I := I))
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => g z.1 z.2 i j) p)
    (hDet : IsUnit (g p.1 p.2).det) (k i j : I) :
    ContDiffAt ℝ 1 (fun z => coordinateChristoffel (g z.1) z.2 k i j) p := by
  let A (z : X × V (I := I)) := g z.1 z.2
  have hInv (i j : I) : ContDiffAt ℝ 1 (fun z => (A z)⁻¹ i j) p :=
    coordinateMatrixInverse_contDiffAt (fun a b => (hg a b).of_le (by norm_num)) hDet i j
  have hPart (i j k : I) : ContDiffAt ℝ 1
      (fun z => metricCoordinateDerivative (g z.1) z.2 i j k) p := by
    have h := coordinatePartial_family_contDiffAt (fun t y => g t y j k) p i (n := 1)
      (by
        change ContDiffAt ℝ (1 + 1) (fun z => g z.1 z.2 j k) p
        convert hg j k using 1
        norm_num)
    simpa only [metricCoordinateDerivative, Nat.cast_one] using h
  unfold coordinateChristoffel
  apply contDiffAt_const.mul
  apply ContDiffAt.sum
  intro l _
  exact (hInv k l).mul (((hPart i j l).add (hPart j i l)).sub (hPart l i j))

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Scalar curvature varies continuously with the point and parameter
in a jointly twice continuously differentiable family of nonsingular metrics. -/
theorem coordinateScalarCurvature_family_continuousAt
    (g : X → V (I := I) → Matrix I I ℝ) (p : X × V (I := I))
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => g z.1 z.2 i j) p)
    (hDet : IsUnit (g p.1 p.2).det) :
    ContinuousAt (fun z => coordinateScalarCurvature (g z.1) (coordinateChristoffel (g z.1)) z.2) p := by
  let A (z : X × V (I := I)) := g z.1 z.2
  have hInv (i j : I) : ContDiffAt ℝ 0 (fun z => (A z)⁻¹ i j) p :=
    coordinateMatrixInverse_contDiffAt (fun a b => (hg a b).of_le (by norm_num)) hDet i j
  have hΓ := coordinateChristoffel_family_contDiffAt g p hg hDet
  have hDΓ (l k i j : I) : ContDiffAt ℝ 0
      (fun z => connectionCoordinateDerivative (coordinateChristoffel (g z.1)) z.2 l k i j) p := by
    let F (t : X) (y : V (I := I)) : ℝ := coordinateChristoffel (g t) y k i j
    exact coordinatePartial_family_contDiffAt_zero F p l (hΓ k i j)
  have hR (i j : I) : ContDiffAt ℝ 0 (fun z => ricciFromConnection
      (coordinateChristoffel (g z.1) z.2) (connectionCoordinateDerivative (coordinateChristoffel (g z.1)) z.2) i j) p := by
    unfold ricciFromConnection
    apply ContDiffAt.sum
    intro k _
    apply ((hDΓ k k i j).sub (hDΓ j k i k)).add
    apply ContDiffAt.sum
    intro l _
    exact (((hΓ k k l).mul (hΓ l i j)).sub
      ((hΓ k j l).mul (hΓ l i k))).of_le (by simp)
  unfold coordinateScalarCurvature
  change ContinuousAt (fun z => ∑ i, ((A z)⁻¹ * ricciFromConnection
    (coordinateChristoffel (g z.1) z.2) (connectionCoordinateDerivative (coordinateChristoffel (g z.1)) z.2)) i i) p
  simp only [Matrix.mul_apply]
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 0)
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact (hInv i j).mul (hR j i)

/-- The scalar curvature of a twice continuously differentiable
coordinate metric is continuous at every nonsingular point. -/
theorem coordinateScalarCurvature_continuousAt_of_contDiffAt
    (g : V (I := I) → Matrix I I ℝ) (x : V (I := I))
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => g z i j) x) (hDet : IsUnit (g x).det) :
    ContinuousAt (fun z => coordinateScalarCurvature g (coordinateChristoffel g) z) x := by
  have h := coordinateScalarCurvature_family_continuousAt (fun _ : ℝ => g) (0, x)
    (fun i j => (hg i j).comp (0, x) contDiffAt_snd) hDet
  exact h.comp (continuousAt_const.prodMk continuousAt_id)

/-- Strictly positive scalar curvature persists near a parameter
and point of a smooth family with an invertible metric there. -/
theorem coordinateScalarCurvature_family_eventually_pos
    (g : X → V (I := I) → Matrix I I ℝ) (p : X × V (I := I))
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z => g z.1 z.2 i j) p)
    (hDet : IsUnit (g p.1 p.2).det)
    (hPos : 0 < coordinateScalarCurvature (g p.1) (coordinateChristoffel (g p.1)) p.2) :
    ∀ᶠ z in 𝓝 p, 0 < coordinateScalarCurvature (g z.1) (coordinateChristoffel (g z.1)) z.2 := by
  have h : ∀ᶠ y : ℝ in 𝓝 (coordinateScalarCurvature (g p.1) (coordinateChristoffel (g p.1)) p.2),
      y ∈ Ioi 0 := isOpen_Ioi.eventually_mem hPos
  exact (coordinateScalarCurvature_family_continuousAt g p hg hDet).eventually h

/-- A small parameter change preserves positive scalar curvature
simultaneously at every point of a compact region. -/
theorem coordinateScalarCurvature_family_eventually_pos_on_compact
    (g : X → V (I := I) → Matrix I I ℝ) (t₀ : X) {K : Set (V (I := I))} (hK : IsCompact K)
    (hg : ∀ x ∈ K, ∀ i j, ContDiffAt ℝ 2 (fun z => g z.1 z.2 i j) (t₀, x))
    (hDet : ∀ x ∈ K, IsUnit (g t₀ x).det)
    (hPos : ∀ x ∈ K, 0 < coordinateScalarCurvature (g t₀) (coordinateChristoffel (g t₀)) x) :
    ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, 0 < coordinateScalarCurvature (g t) (coordinateChristoffel (g t)) x := by
  apply hK.eventually_forall_of_forall_eventually
  intro x hx
  exact coordinateScalarCurvature_family_eventually_pos g (t₀, x) (hg x hx) (hDet x hx) (hPos x hx)

omit [DecidableEq I] in
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Positive definiteness persists under small continuous changes
of a real symmetric matrix. Compactness of the unit sphere makes
the strict quadratic inequality uniform in the vector. -/
theorem matrixPosDef_eventually_of_contDiffAt_zero
    (g : X → Matrix I I ℝ) (t₀ : X) (hg : ∀ i j, ContDiffAt ℝ 0 (fun t => g t i j) t₀)
    (hSymm : ∀ᶠ t in 𝓝 t₀, (g t).IsHermitian) (hPos : (g t₀).PosDef) :
    ∀ᶠ t in 𝓝 t₀, (g t).PosDef := by
  let K := Metric.sphere (0 : V (I := I)) 1
  let q (t : X) (v : V (I := I)) := v ⬝ᵥ (g t *ᵥ v)
  have hK : IsCompact K := isCompact_sphere _ _
  have hC (v : V (I := I)) : ContinuousAt (fun z : X × V (I := I) => q z.1 z.2) (t₀, v) := by
    unfold q dotProduct mulVec
    apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 0)
    apply ContDiffAt.sum
    intro i _
    have hV (j : I) : ContDiffAt ℝ 0 (fun z : X × V (I := I) => z.2 j) (t₀, v) :=
      (contDiff_apply ℝ (fun _ : I => ℝ) j).contDiffAt.comp (t₀, v) contDiffAt_snd
    apply (hV i).mul
    apply ContDiffAt.sum
    intro j _
    exact ((hg i j).comp (t₀, v) contDiffAt_fst).mul (hV j)
  have hUniform : ∀ᶠ t in 𝓝 t₀, ∀ v ∈ K, 0 < q t v := by
    apply hK.eventually_forall_of_forall_eventually
    intro v hv
    have hv' : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    have hv₀ : v ≠ 0 := fun h => by simp [h] at hv'
    have hq : q t₀ v ∈ Ioi (0 : ℝ) := by simpa [q, star_trivial] using hPos.dotProduct_mulVec_pos hv₀
    exact (hC v).eventually (isOpen_Ioi.eventually_mem hq)
  filter_upwards [hUniform, hSymm] with t ht htS
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨htS, ?_⟩
  intro v hv
  let r := ‖v‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hMem : r • v ∈ K := by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  have hQ := ht (r • v) hMem
  change 0 < (r • v) ⬝ᵥ (g t *ᵥ (r • v)) at hQ
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at hQ
  simpa only [star_trivial] using pos_of_mul_pos_right hQ (mul_nonneg hr.le hr.le)

/-- Positive definiteness and positive scalar curvature persist on a compact
coordinate region in a jointly smooth symmetric family. -/
theorem positiveSmoothCoordinateMetric_family_eventually_on_compact
    (g : X → V (I := I) → Matrix I I ℝ) (t₀ : X) {K : Set (V (I := I))} (hK : IsCompact K)
    {U : Set (X × V (I := I))} (hU : IsOpen U) (hK' : ∀ x ∈ K, (t₀, x) ∈ U)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun z => g z.1 z.2 i j) U)
    (hSymm : ∀ t x, (g t x).IsHermitian) (hPos : ∀ x ∈ K, positiveSmoothCoordinateMetricAt (g t₀) x) :
    ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, positiveSmoothCoordinateMetricAt (g t) x := by
  have hRegular (z : X × V (I := I)) (hz : z ∈ U) (i j : I) :
      ContDiffAt ℝ ∞ (fun w => g w.1 w.2 i j) z := (hg i j).contDiffAt (hU.mem_nhds hz)
  have hSlice (p : X × V (I := I)) : ContDiffAt ℝ ∞ (fun y : V (I := I) => (p.1, y)) p.2 :=
    contDiffAt_const.prodMk contDiffAt_id
  have hSmooth : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, ∀ i j, ContDiffAt ℝ ∞ (fun y => g t y i j) x := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    exact (hU.eventually_mem (hK' x hx)).mono fun z hz i j => by
      have h := (hRegular z hz i j).comp z.2 (hSlice z)
      simpa only [Function.comp_def] using h
  have hDef : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, (g t x).PosDef := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    exact matrixPosDef_eventually_of_contDiffAt_zero (Function.uncurry g) (t₀, x)
      (fun i j => (hRegular (t₀, x) (hK' x hx) i j).of_le (by simp))
      (.of_forall fun z => hSymm z.1 z.2) (hPos x hx).1
  have hScalar := coordinateScalarCurvature_family_eventually_pos_on_compact g t₀ hK
    (fun x hx i j => (hRegular (t₀, x) (hK' x hx) i j).of_le (by simp))
    (fun x hx => (Matrix.isUnit_iff_isUnit_det _).mp (hPos x hx).1.isUnit) (fun x hx => (hPos x hx).2.2)
  filter_upwards [hSmooth, hDef, hScalar] with t hS hD hR x hx
  exact ⟨hD x hx, hS x hx, hR x hx⟩

end

end Uniruledness.AbelianCover
