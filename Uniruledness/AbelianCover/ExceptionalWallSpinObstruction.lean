import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Order.IntermediateValue
import Uniruledness.AbelianCover.CliffordSpinScalarKernel
import Uniruledness.AbelianCover.ExceptionalWallSpinPath

/-!
# The exceptional-wall Spin path has no periodic replacement
-/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Module

noncomputable section

variable {I M : Type*} [Fintype I] [DecidableEq I] [AddCommGroup M] [Module ℝ M]
  (Q : QuadraticForm ℝ M) (e : Basis I ℝ M)

private theorem clifford_conjugation_relative_commutes (a b v : CliffordAlgebra Q)
    (ha : star a * a = 1) (hb : star b * b = 1)
    (h : a * v * star a = b * v * star b) :
    Commute (star b * a) v := by
  change star b * a * v = v * (star b * a)
  have hLeft : a * v * star a * a = a * v := by rw [mul_assoc, ha, mul_one]
  have hRight : star b * (b * v * star b) = v * star b := by
    rw [← mul_assoc, ← mul_assoc (star b) b v, hb, one_mul]
  calc
    _ = star b * (a * v * star a * a) := by rw [hLeft, mul_assoc]
    _ = star b * (b * v * star b * a) := by rw [h]
    _ = _ := by rw [← mul_assoc, hRight, mul_assoc]

private theorem exceptionalWallSpinPath_continuous
    [TopologicalSpace (CliffordAlgebra Q)] [IsModuleTopology ℝ (CliffordAlgebra Q)]
    [ContinuousMul (CliffordAlgebra Q)] (u v : Fin 3 → M) :
    Continuous (exceptionalWallSpinPath Q u v) := by
  letI : ContinuousAdd (CliffordAlgebra Q) := IsModuleTopology.toContinuousAdd ℝ _
  have h (i : Fin 3) : Continuous fun t : ℝ =>
      cliffordPlaneRotor Q (u i) (v i) (exceptionalWallSpinHalfAngle t i) := by
    have hAngle : Continuous fun t : ℝ => exceptionalWallSpinHalfAngle t i := by
      fin_cases i <;> simp [exceptionalWallSpinHalfAngle] <;> fun_prop
    have hCos : Continuous fun t : ℝ => Real.cos (exceptionalWallSpinHalfAngle t i) • ι Q (u i) :=
      (Real.continuous_cos.comp hAngle).smul
        (continuous_const : Continuous (fun _ : ℝ => ι Q (u i)))
    have hSin : Continuous fun t : ℝ => Real.sin (exceptionalWallSpinHalfAngle t i) • ι Q (v i) :=
      (Real.continuous_sin.comp hAngle).smul
        (continuous_const : Continuous (fun _ : ℝ => ι Q (v i)))
    have hCurve : Continuous fun t : ℝ =>
        (Real.cos (exceptionalWallSpinHalfAngle t i) • ι Q (u i) +
          Real.sin (exceptionalWallSpinHalfAngle t i) • ι Q (v i)) * ι Q (u i) :=
      (hCos.add hSin).mul (continuous_const : Continuous (fun _ : ℝ => ι Q (u i)))
    simpa only [cliffordPlaneRotor, map_add, map_smul] using hCurve
  exact ((h 0).mul (h 1)).mul (h 2)

/-- The exceptional-wall rotation path has no continuous periodic Spin
lift, since any other lift differs from the explicit path by a scalar sign. -/
theorem exceptionalWallSpinPath_no_periodicLift
    (he : ∀ i, Q (e i) = -1) (hOrtho : Pairwise fun i j => Q.IsOrtho (e i) (e j))
    (u v : Fin 3 → M) (hu : ∀ i, Q (u i) = -1) (hv : ∀ i, Q (v i) = -1)
    (huv : ∀ i, Q.IsOrtho (u i) (v i)) :
    letI : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ (CliffordAlgebra Q)
    ¬ ∃ s : ℝ → CliffordAlgebra Q, Continuous s ∧ Function.Periodic s 1 ∧
      (∀ t, s t ∈ spinGroup Q) ∧
      ∀ t i, s t * ι Q (e i) * star (s t) =
        exceptionalWallSpinPath Q u v t * ι Q (e i) * star (exceptionalWallSpinPath Q u v t) := by
  letI : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ (CliffordAlgebra Q)
  letI : IsModuleTopology ℝ (CliffordAlgebra Q) := ⟨rfl⟩
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let E := equivExterior Q
  let b := (e.reindex (Fintype.equivFin I)).ExteriorAlgebra
  letI : Module.Finite ℝ (CliffordAlgebra Q) := Module.Finite.of_basis (b.map E.symm)
  letI : IsTopologicalRing (CliffordAlgebra Q) := IsModuleTopology.isTopologicalRing ℝ _
  rintro ⟨s, hS, hPeriod, hSpin, hAction⟩
  let r := exceptionalWallSpinPath Q u v
  have hR : Continuous r := exceptionalWallSpinPath_continuous Q u v
  have hRSpin (t : ℝ) : r t ∈ spinGroup Q := exceptionalWallSpinPath_mem_spin Q u v hu hv huv t
  let c (t : ℝ) := star (r t) * s t
  have hStar : Continuous (fun a : CliffordAlgebra Q => star a) :=
    IsModuleTopology.continuous_of_linearMap (reverse.comp involute.toLinearMap)
  have hC : Continuous c := (hStar.comp hR).mul hS
  have hCSign (t : ℝ) : c t = 1 ∨ c t = -1 := by
    apply cliffordSpin_eq_one_or_neg_one_of_commutes_basis Q e he hOrtho
    · exact (spinGroup Q).mul_mem (spinGroup.star_mem (hRSpin t)) (hSpin t)
    · intro i
      exact clifford_conjugation_relative_commutes Q (s t) (r t) (ι Q (e i))
        (spinGroup.star_mul_self_of_mem (hSpin t)) (spinGroup.star_mul_self_of_mem (hRSpin t))
        (hAction t i)
  let F := (ExteriorAlgebra.algebraMapInv (R := ℝ) (M := M)).toLinearMap.comp E.toLinearMap
  have hFOne : F 1 = 1 := by simp [F, E]
  let f (t : ℝ) := F (c t)
  have hF : Continuous f := (IsModuleTopology.continuous_of_linearMap F).comp hC
  have hFSign (t : ℝ) : f t = 1 ∨ f t = -1 := by
    rcases hCSign t with h | h
    · left; simp [f, h, hFOne]
    · right; simp [f, h, hFOne]
  have hFRel : f 1 = -f 0 := by
    have hs : s 1 = s 0 := by simpa using hPeriod 0
    have hr : r 1 = -r 0 := by simpa [r] using exceptionalWallSpinPath_add_one Q u v 0
    simp only [f, c, hs, hr, star_neg, neg_mul, map_neg]
  have hMid : (0 : ℝ) ∈ f '' Set.Icc (0 : ℝ) 1 := by
    rcases hFSign 0 with h | h
    · exact intermediate_value_Icc' zero_le_one hF.continuousOn (by simp [hFRel, h])
    · exact intermediate_value_Icc zero_le_one hF.continuousOn (by simp [hFRel, h])
  obtain ⟨t, _, ht⟩ := hMid
  rcases hFSign t with h | h <;> linarith

end

end Uniruledness.AbelianCover
