import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Uniruledness.AbelianCover.FermatPowerManifold

/-!
# A nowhere vanishing holomorphic volume form on every Fermat power
-/

namespace Uniruledness.AbelianCover

open Bundle Matrix
open scoped ContDiff Manifold

noncomputable section

private abbrev V (m : ℕ) := Fin m → ℂ
private abbrev T (m : ℕ) := Fin m → fermatProjectiveComplexCurve
private abbrev C (m : ℕ) := 𝓘(ℂ, V m)

local instance fermatPowerCanonicalCharts (m : ℕ) : ChartedSpace (V m) (T m) := fermatPowerChartedSpace m
local instance fermatPowerCanonicalComplexManifold (m : ℕ) : IsManifold (C m) ω (T m) := fermatPower_isManifold m ℂ

private abbrev TV (m : ℕ) := TangentSpace (M := T m) (C m)

/-- The determinant of the tangent coordinates defines a complex top
form on the tangent fibers of the Fermat power. -/
def fermatPowerCanonicalForm {m : ℕ} (p : T m) : (TV m p) [⋀^Fin m]→ₗ[ℂ] ℂ :=
  Matrix.detRowAlternating

set_option backward.isDefEq.respectTransparency false in
private theorem fermatPowerComplexTangentTrivialization_symm {m : ℕ} (x p : T m)
    (h : p ∈ (chartAt (V m) x).source) (v : V m) :
    (trivializationAt (V m) (TV m) x).symm p v = v := by
  have hb : p ∈ (trivializationAt (V m) (TV m) x).baseSet := h
  refine (Bundle.Trivialization.symmL_apply (R := ℂ) (trivializationAt (V m) (TV m) x) hb v).symm.trans ?_
  rw [TangentBundle.symmL_trivializationAt_eq_core hb]
  change tangentCoordChange (C m) x p p v = v
  rw [fermatPowerComplexTangentCoordChange_eq_id x p p h (mem_chart_source (V m) p)]
  rfl

/-- In every product chart the top form has constant coefficients,
so it is a holomorphic volume form. -/
theorem fermatPowerCanonicalForm_in_coordinates {m : ℕ} (x p : T m)
    (h : p ∈ (chartAt (V m) x).source) (v : Fin m → V m) :
    fermatPowerCanonicalForm p (fun i => (trivializationAt (V m) (TV m) x).symm p (v i)) =
      (Matrix.of v).det := by
  have hv : (fun i => (trivializationAt (V m) (TV m) x).symm p (v i)) = (fun i => (v i : TV m p)) :=
    funext (fun i => fermatPowerComplexTangentTrivialization_symm x p h (v i))
  rw [hv]
  rfl

theorem fermatPowerCanonicalForm_ne_zero {m : ℕ} (p : T m) : fermatPowerCanonicalForm p ≠ 0 := by
  have h : fermatPowerCanonicalForm p (fun i => ((1 : Matrix (Fin m) (Fin m) ℂ) i : TV m p)) = 1 :=
    Matrix.det_one
  intro hz
  rw [hz] at h
  change (0 : ℂ) = 1 at h
  exact zero_ne_one h

end

end Uniruledness.AbelianCover
