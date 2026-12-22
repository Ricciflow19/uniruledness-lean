import Uniruledness.AbelianCover.KahlerRealCoordinateMetricInvariance

/-!
# The real metric associated with a closed positive complex two-form
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap ContinuousLinearMap
open scoped BigOperators ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
private abbrev Form (k : ℕ) := E [⋀^Fin k]→L[ℝ] ℝ

private def modelComplexStructure : E →L[ℝ] E :=
  ((Complex.I • (1 : E →L[ℂ] E)) : E →L[ℂ] E).restrictScalars ℝ

private def oneFormComplexStructure : Form (E := E) 1 →L[ℝ] (E →L[ℝ] ℝ) :=
  ((compL ℝ E E ℝ).flip modelComplexStructure).comp
    (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The bilinear metric tensor obtained from a two-form by applying the
complex structure to its second argument. The construction depends
continuously and linearly on the two-form. -/
def kahlerMetricBilinearFormMap : Form (E := E) 2 →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  ((compL ℝ E (Form (E := E) 1) (E →L[ℝ] ℝ)) oneFormComplexStructure).comp
    (curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 1)).toContinuousLinearMap

@[simp] theorem kahlerMetricBilinearFormMap_apply (η : Form (E := E) 2) (u v : E) :
    kahlerMetricBilinearFormMap η u v = η ![u, Complex.I • v] := by
  change η.curryLeft u (fun _ : Fin 1 => Complex.I • v) = _
  rw [curryLeft_apply_apply]
  congr
  funext i
  fin_cases i <;> rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem form_flip (η : Form (E := E) 2) (u v : E) : η ![v,u] = -η ![u,v] := by
  have h : ![v,u] = ![u,v] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact η.toAlternatingMap.map_swap _ Fin.zero_ne_one

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem form_neg_left (η : Form (E := E) 2) (u v : E) : η ![-u,v] = -η ![u,v] := by
  have h (x : E) : η ![x,v] = η.curryLeft x (fun _ => v) := by
    rw [curryLeft_apply_apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  rw [h (-u), h u, map_neg, ContinuousAlternatingMap.neg_apply]

/-- A real form of type (1,1) supplies a symmetric metric tensor. -/
theorem kahlerMetricBilinearFormMap_symm (η : Form (E := E) 2)
    (hJ : ∀ u v : E, η ![Complex.I • u,Complex.I • v] = η ![u,v]) (u v : E) :
    kahlerMetricBilinearFormMap η u v = kahlerMetricBilinearFormMap η v u := by
  rw [kahlerMetricBilinearFormMap_apply,kahlerMetricBilinearFormMap_apply]
  have h := hJ (Complex.I • v) u
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, form_neg_left, form_flip η u (Complex.I • v)] at h
  linarith

/-- The bilinear tensor commutes with pullback by complex linear maps. -/
theorem kahlerMetricBilinearFormMap_pullback {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (η : Form (E := F) 2) (A : E →L[ℂ] F) :
    kahlerMetricBilinearFormMap (η.compContinuousLinearMap (A.restrictScalars ℝ)) =
      (kahlerMetricBilinearFormMap η).bilinearComp (A.restrictScalars ℝ) (A.restrictScalars ℝ) := by
  ext u v
  rw [kahlerMetricBilinearFormMap_apply]
  change η ((A.restrictScalars ℝ) ∘ ![u, Complex.I • v]) = kahlerMetricBilinearFormMap η (A u) (A v)
  rw [kahlerMetricBilinearFormMap_apply]
  congr 1
  funext i
  fin_cases i <;> simp

end

end Uniruledness.AbelianCover
