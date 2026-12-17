import Uniruledness.AbelianCover.PuncturedLaurentCircle
import Uniruledness.AbelianCover.ParametricLaurentCoefficient

/-!
# Laurent projection removes one punctured coordinate
-/

namespace Uniruledness.AbelianCover

open Metric Set

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℂ

/-- The coordinate domain with exactly the specified nonvanishing
requirements. -/
def puncturedCoordinates {n : ℕ} (J : Finset (Fin n)) : Set (V n) :=
  {z | ∀ i ∈ J, z i ≠ 0}

theorem isOpen_puncturedCoordinates {n : ℕ} (J : Finset (Fin n)) :
    IsOpen (puncturedCoordinates J) := by
  induction J using Finset.induction_on with
  | empty => simpa [puncturedCoordinates] using (isOpen_univ : IsOpen (univ : Set (V n)))
  | insert i J hi hJ =>
      have h : puncturedCoordinates (insert i J) =
          (fun z : V n => z i) ⁻¹' ({0}ᶜ : Set ℂ) ∩ puncturedCoordinates J := by
        ext z
        simp [puncturedCoordinates, Finset.forall_mem_insert]
      rw [h]
      exact ((isClosed_singleton (X := ℂ) (x := 0)).isOpen_compl.preimage (continuous_apply i)).inter hJ

private theorem update_mem_puncturedCoordinates {n : ℕ} {J : Finset (Fin n)}
    {i : Fin n} {x : V n} (hx : x ∈ puncturedCoordinates (J.erase i)) {z : ℂ} (hz : z ≠ 0) :
    Function.update x i z ∈ puncturedCoordinates J := by
  intro j hj
  by_cases h : j = i
  · subst j
    simpa only [Function.update_self] using hz
  · simpa only [Function.update_of_ne h] using hx j (Finset.mem_erase.mpr ⟨h, hj⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Extract a Laurent coefficient in one coordinate, leaving a function
of all the other coordinates. -/
def toricCoordinateLaurentStep {n : ℕ} (i : Fin n) (r : ℝ) (m : ℤ) (f : V n → E)
    (x : V n) : E :=
  annularLaurentCoefficient (fun z => f (Function.update x i z)) r m

/-- Equality on the domain with one more nonzero coordinate gives
equality of the extracted coefficients. -/
theorem toricCoordinateLaurentStep_congr {n : ℕ} {J : Finset (Fin n)}
    {f g : V n → E} (h : EqOn f g (puncturedCoordinates J))
    (i : Fin n) {r : ℝ} (hr : 0 < r) (m : ℤ) :
    EqOn (toricCoordinateLaurentStep i r m f) (toricCoordinateLaurentStep i r m g)
      (puncturedCoordinates (J.erase i)) := by
  intro x hx
  apply annularLaurentCoefficient_congr hr.le
  intro z hz
  have hz₀ : z ≠ 0 := by
    rintro rfl
    have he : (0 : ℝ) = r := by simpa using hz
    exact hr.ne' he.symm
  exact h (update_mem_puncturedCoordinates hx hz₀)

set_option maxHeartbeats 5800000 in
/-- The coefficient in a punctured coordinate is independent of its
chosen positive radius. -/
theorem toricCoordinateLaurentStep_radius_eq {n : ℕ} {J : Finset (Fin n)}
    {f : V n → E} (hf : DifferentiableOn ℂ f (puncturedCoordinates J))
    (i : Fin n) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (m : ℤ) :
    EqOn (toricCoordinateLaurentStep i r m f) (toricCoordinateLaurentStep i R m f)
      (puncturedCoordinates (J.erase i)) := by
  intro x hx
  apply puncturedLaurentCoefficient_eq _ hr hR m
  intro z hz
  have hmem := update_mem_puncturedCoordinates hx hz
  exact ((hf _ hmem).differentiableAt ((isOpen_puncturedCoordinates J).mem_nhds hmem)).comp z
    ((differentiable_coordinate_update i x) z)

variable [CompleteSpace E]

/-- Laurent coefficient extraction leaves a holomorphic function on
the coordinate domain with the corresponding nonvanishing requirement removed. -/
theorem toricCoordinateLaurentStep_differentiableOn {n : ℕ} {J : Finset (Fin n)}
    {f : V n → E} (hf : DifferentiableOn ℂ f (puncturedCoordinates J))
    (i : Fin n) {r : ℝ} (hr : 0 < r) (m : ℤ) :
    DifferentiableOn ℂ (toricCoordinateLaurentStep i r m f) (puncturedCoordinates (J.erase i)) :=
  coordinateLaurentCoefficient_differentiableOn i (isOpen_puncturedCoordinates _) (isOpen_puncturedCoordinates J)
    hf (fun _ hx _ hz => update_mem_puncturedCoordinates hx hz) hr m

/-- A holomorphic toric function is recovered by summing the Laurent
series in any one nonzero coordinate. -/
theorem toricCoordinateLaurentStep_hasSum {n : ℕ} {J : Finset (Fin n)}
    {f : V n → E} (hf : DifferentiableOn ℂ f (puncturedCoordinates J))
    (i : Fin n) {x : V n} (hx : x ∈ puncturedCoordinates (J.erase i)) (hi : x i ≠ 0) :
    HasSum (fun m : ℤ => x i ^ m • toricCoordinateLaurentStep i 1 m f x) (f x) := by
  have h (z : ℂ) (hz : z ≠ 0) : DifferentiableAt ℂ (fun z => f (Function.update x i z)) z := by
    have hmem := update_mem_puncturedCoordinates hx hz
    exact ((hf _ hmem).differentiableAt ((isOpen_puncturedCoordinates J).mem_nhds hmem)).comp z
      ((differentiable_coordinate_update i x) z)
  simpa only [toricCoordinateLaurentStep, Function.update_eq_self] using puncturedLaurent_hasSum h hi

end

end Uniruledness.AbelianCover
