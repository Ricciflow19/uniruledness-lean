import Uniruledness.AbelianCover.ComplexCoordinateRegularity
import Uniruledness.AbelianCover.ParametricPuncturedLaurent
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Laurent projections in finite-dimensional complex coordinate spaces
-/

namespace Uniruledness.AbelianCover

open Set
open scoped ContDiff

noncomputable section

private def complexFinSuccProductEquiv (n : ℕ) :
    (Fin (n + 1) → ℂ) ≃L[ℂ] (Fin n → ℂ) × ℂ :=
  (show (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) × ℂ from
    { toFun := fun v => (Fin.tail v, v 0)
      invFun := fun p => Fin.cons p.2 p.1
      left_inv := Fin.cons_self_tail
      right_inv := by rintro ⟨v, z⟩; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A complex differentiable function on an open product of a finite
coordinate space and a complex line is real smooth. -/
theorem contDiffOn_real_of_complexDifferentiableOn_prod_coordinate {n : ℕ}
    {f : (Fin n → ℂ) × ℂ → E} {U : Set ((Fin n → ℂ) × ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : ContDiffOn ℝ ∞ f U := by
  let e := complexFinSuccProductEquiv n
  have hD : DifferentiableOn ℂ (f ∘ e) (e ⁻¹' U) :=
    hf.comp e.differentiable.differentiableOn (fun _ h => h)
  have h := contDiffOn_real_of_complexDifferentiableOn (hU.preimage e.continuous) hD
  have hinv : ContDiff ℝ ∞ (e.symm : (Fin n → ℂ) × ℂ → (Fin (n + 1) → ℂ)) :=
    (e.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff
  have hMap : MapsTo e.symm U (e ⁻¹' U) := fun p hp => by simpa only [mem_preimage, e.apply_symm_apply] using hp
  apply (h.comp hinv.contDiffOn hMap).congr
  intro p _
  exact congrArg f (e.apply_symm_apply p)

/-- A positive Laurent projection is holomorphic on the full
coordinate domain in its chosen variable and all other coordinates. -/
theorem coordinatePuncturedLaurentPositive_differentiableOn {n : ℕ}
    {B : Set (Fin n → ℂ)} (hB : IsOpen B) {f : (Fin n → ℂ) × ℂ → E}
    (hf : DifferentiableOn ℂ f (B ×ˢ {z : ℂ | z ≠ 0})) :
    DifferentiableOn ℂ
      (fun p : (Fin n → ℂ) × ℂ => puncturedLaurentPositive (fun z => f (p.1, z)) p.2)
      (B ×ˢ univ) :=
  parametricPuncturedLaurentPositive_differentiableOn hB hf
    ((contDiffOn_real_of_complexDifferentiableOn_prod_coordinate
      (hB.prod (isClosed_singleton (X := ℂ) (x := 0)).isOpen_compl) hf).of_le (by simp))

/-- A negative Laurent projection is holomorphic on the full
coordinate domain in the inverse variable and all other coordinates. -/
theorem coordinatePuncturedLaurentNegative_differentiableOn {n : ℕ}
    {B : Set (Fin n → ℂ)} (hB : IsOpen B) {f : (Fin n → ℂ) × ℂ → E}
    (hf : DifferentiableOn ℂ f (B ×ˢ {z : ℂ | z ≠ 0})) :
    DifferentiableOn ℂ
      (fun p : (Fin n → ℂ) × ℂ => puncturedLaurentNegative (fun z => f (p.1, z)) p.2)
      (B ×ˢ univ) :=
  parametricPuncturedLaurentNegative_differentiableOn hB hf
    ((contDiffOn_real_of_complexDifferentiableOn_prod_coordinate
      (hB.prod (isClosed_singleton (X := ℂ) (x := 0)).isOpen_compl) hf).of_le (by simp))

end

end Uniruledness.AbelianCover
