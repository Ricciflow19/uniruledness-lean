import Mathlib.Analysis.ODE.ExistUnique
import Uniruledness.AbelianCover.CoordinateMetricRegularity

/-! The geodesic equation for a finite-dimensional coordinate metric. -/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped BigOperators ContDiff Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev V := I → ℝ

/-- Contract the first input index of the connection with a vector. -/
def coordinateConnectionMatrix (Γ : I → I → I → ℝ) (u : V (I := I)) : Matrix I I ℝ :=
  Matrix.of fun k j => ∑ i, u i * Γ k i j

/-- The first-order form of the Christoffel geodesic equation. -/
def coordinateGeodesicVectorField (g : V (I := I) → Matrix I I ℝ) (z : V (I := I) × V (I := I)) :
    V (I := I) × V (I := I) :=
  (z.2, -(coordinateConnectionMatrix (coordinateChristoffel g z.1) z.2 *ᵥ z.2))

/-- The geodesic vector field loses one derivative of the metric coefficients. -/
theorem coordinateGeodesicVectorField_contDiffAt_of_succ (g : V (I := I) → Matrix I I ℝ)
    {n : ℕ∞ω}
    (x u : V (I := I)) (hDet : IsUnit (g x).det)
    (hg : ∀ i j, ContDiffAt ℝ (n + 1) (fun y => g y i j) x) :
    ContDiffAt ℝ n (coordinateGeodesicVectorField g) (x, u) := by
  have hV (i : I) : ContDiffAt ℝ n (fun z : V (I := I) × V (I := I) => z.2 i) (x, u) :=
    (contDiff_apply ℝ (fun _ : I => ℝ) i).contDiffAt.comp (x, u) contDiffAt_snd
  have hFst : ContDiffAt ℝ n (Prod.fst : V (I := I) × V (I := I) → V (I := I)) (x, u) := contDiffAt_fst
  have hΓ (k i j : I) : ContDiffAt ℝ n
      (fun z : V (I := I) × V (I := I) => coordinateChristoffel g z.1 k i j) (x, u) := by
    have h := (coordinateChristoffel_contDiffAt_of_succ hg hDet k i j).comp (x, u) hFst
    simpa only [Function.comp_def] using h
  have hC (k j : I) : ContDiffAt ℝ n
      (fun z : V (I := I) × V (I := I) => coordinateConnectionMatrix (coordinateChristoffel g z.1) z.2 k j) (x, u) :=
    ContDiffAt.sum fun i _ => (hV i).mul (hΓ k i j)
  unfold coordinateGeodesicVectorField
  apply contDiffAt_snd.prodMk
  apply contDiffAt_pi.mpr
  intro i
  simp only [Pi.neg_apply, Matrix.mulVec, dotProduct]
  exact (ContDiffAt.sum fun j _ => (hC i j).mul (hV j)).neg

/-- A nonsingular twice continuously differentiable metric yields a
continuously differentiable geodesic vector field. -/
theorem coordinateGeodesicVectorField_contDiffAt (g : V (I := I) → Matrix I I ℝ)
    (x u : V (I := I)) (hDet : IsUnit (g x).det)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x) :
    ContDiffAt ℝ 1 (coordinateGeodesicVectorField g) (x, u) := by
  apply coordinateGeodesicVectorField_contDiffAt_of_succ g x u hDet
  intro i j
  convert hg i j using 1; norm_num

/-- The geodesic equation has local solutions with every initial
position and velocity sufficiently close to the specified pair. -/
theorem coordinateGeodesicVectorField_exists_local_flow (g : V (I := I) → Matrix I I ℝ)
    (x u : V (I := I)) (hDet : IsUnit (g x).det)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x) :
    ∃ F : (V (I := I) × V (I := I)) → ℝ → (V (I := I) × V (I := I)),
      ∀ᶠ p in 𝓝 (x, u) ×ˢ 𝓝 (0 : ℝ),
        F p.1 0 = p.1 ∧ HasDerivAt (F p.1) (coordinateGeodesicVectorField g (F p.1 p.2)) p.2 :=
  (coordinateGeodesicVectorField_contDiffAt g x u hDet hg).exists_eventually_eq_hasDerivAt 0

end

end Uniruledness.AbelianCover
