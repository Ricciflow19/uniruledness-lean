import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Continuous square roots on simply connected domains
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]

/-- A nonvanishing complex-valued continuous function on a simply
connected and locally path connected space has a continuous square root. -/
theorem exists_continuousComplexSquareRoot (f : C(A, ℂ)) (hf : ∀ a, f a ≠ 0) :
    ∃ g : C(A, ℂ), ∀ a, g a ^ 2 = f a := by
  have hNorm (a : A) : ‖f a‖ ≠ 0 := norm_ne_zero_iff.mpr (hf a)
  have hNormℂ (a : A) : (‖f a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hNorm a)
  let n (a : A) := f a / (‖f a‖ : ℂ)
  have hMem (a : A) : n a ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖f a / (‖f a‖ : ℂ)‖ = 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), div_self (hNorm a)]
  have hCont : Continuous n := by
    exact f.continuous.div (Complex.continuous_ofReal.comp (continuous_norm.comp f.continuous)) hNormℂ
  let u : C(A, Circle) := ⟨fun a => ⟨n a, hMem a⟩, hCont.subtype_mk hMem⟩
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨t, ht⟩ := Circle.exp_surjective (u a₀)
  obtain ⟨θ, ⟨_, hθ⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts u a₀ t ht
  let g (a : A) := (Real.sqrt ‖f a‖ : ℂ) * ((Circle.exp (θ a / 2) : Circle) : ℂ)
  have hPhase : Continuous (fun a => ((Circle.exp (θ a / 2) : Circle) : ℂ)) :=
    continuous_subtype_val.comp (Circle.exp.continuous.comp (θ.continuous.div_const 2))
  have hMag : Continuous (fun a => (Real.sqrt ‖f a‖ : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_norm.comp f.continuous))
  refine ⟨⟨g, hMag.mul hPhase⟩, fun a => ?_⟩
  have hCircle : Circle.exp (θ a / 2) ^ 2 = u a := by
    rw [pow_two, ← Circle.exp_add, show θ a / 2 + θ a / 2 = θ a by ring]
    exact congrFun hθ a
  have hPhaseSq : (((Circle.exp (θ a / 2) : Circle) : ℂ)) ^ 2 = n a := by
    rw [← Circle.coe_pow, hCircle]
    rfl
  have hMagSq : (Real.sqrt ‖f a‖ : ℂ) ^ 2 = (‖f a‖ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _)]
  change ((Real.sqrt ‖f a‖ : ℂ) * ((Circle.exp (θ a / 2) : Circle) : ℂ)) ^ 2 = f a
  rw [mul_pow, hPhaseSq, hMagSq]
  change (‖f a‖ : ℂ) * (f a / (‖f a‖ : ℂ)) = f a
  rw [mul_comm, div_mul_cancel₀ _ (hNormℂ a)]

end

end Uniruledness.AbelianCover
