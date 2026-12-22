import Uniruledness.AbelianCover.CoordinateOneFormWedge
import Uniruledness.AbelianCover.CoordinateTwoFormPoincare

/-!
# Wedge powers of locally exact two-forms
-/

namespace Uniruledness.AbelianCover

open Filter ContinuousAlternatingMap
open scoped ContDiff Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private abbrev Form (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) :=
  V [⋀^Fin n]→L[ℝ] ℝ

/-- Wedge powers of a coordinate two-form. The zeroth power is the
constant zero-degree form with coefficient one. -/
def coordinateTwoFormPower (η : Form E 2) : (k : ℕ) → Form E (2 * k)
  | 0 => constOfIsEmpty ℝ E (Fin 0) 1
  | k + 1 => coordinateWedgeTwo η (coordinateTwoFormPower η k)

/-- Interchanging the two entries of a two-form changes its sign. -/
theorem coordinateTwoForm_apply_flip (η : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    η ![v, u] = -η ![u, v] := by
  have h := η.toAlternatingMap.map_swap (![u, v]) (i := 0) (j := 1) Fin.zero_ne_one
  have hSwap : (![u, v] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![v, u] := by
    funext i
    fin_cases i <;> simp
  change η ((![u, v] : Fin 2 → E) ∘ Equiv.swap 0 1) = -η ![u, v] at h
  rwa [hSwap] at h

/-- The first wedge power is the original two-form. -/
theorem coordinateTwoFormPower_one (η : E [⋀^Fin 2]→L[ℝ] ℝ) : coordinateTwoFormPower η 1 = η := by
  ext v
  rw [coordinateTwoFormPower, coordinateWedgeTwo_apply_eq_sum]
  have hI : Finset.Ici (0 : Fin 1) = Finset.univ := by decide
  rw [Fin.sum_univ_one, hI, Fin.sum_univ_one]
  norm_num only [Fin.val_zero, Nat.zero_add, pow_zero, one_zsmul]
  change (1 / 2 : ℝ) * (η ![v 0, v 1] * 1 - η ![v 1, v 0] * 1) = η v
  have hV : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
  rw [coordinateTwoForm_apply_flip η (v 0) (v 1), hV]
  ring

set_option maxHeartbeats 3500000 in
/-- The square of a two-form evaluated on four fixed vectors. -/
theorem coordinateTwoFormPower_two_apply (η : E [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → E) :
    coordinateTwoFormPower η 2 v = 2 *
      (η ![v 0, v 1] * η ![v 2, v 3] - η ![v 0, v 2] * η ![v 1, v 3] + η ![v 0, v 3] * η ![v 1, v 2]) := by
  rw [coordinateTwoFormPower, coordinateTwoFormPower_one, coordinateWedgeTwo_apply_eq_sum]
  have h₀ : Finset.Ici (0 : Fin 3) = Finset.univ := by decide
  have h₁ : Finset.Ici (1 : Fin 3) = {1, 2} := by decide
  have h₂ : Finset.Ici (2 : Fin 3) = {2} := by decide
  rw [Fin.sum_univ_three, h₀, h₁, h₂, Fin.sum_univ_three, Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_singleton]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_add, pow_zero, pow_one, Nat.reduceAdd,
    Int.reducePow, one_zsmul, neg_one_zsmul, ← sub_eq_add_neg]
  have hTerms (i j k l : Fin 4) :
      η ![v i, v j] * η ![v k, v l] - η ![v j, v i] * η ![v k, v l] =
        2 * η ![v i, v j] * η ![v k, v l] := by
    rw [coordinateTwoForm_apply_flip]
    ring
  have h01 : (0 : Fin 3).removeNth ((0 : Fin 3).castSucc.removeNth v) = ![v 2, v 3] := by
    funext i
    fin_cases i <;> rfl
  have h02 : (1 : Fin 3).removeNth ((0 : Fin 3).castSucc.removeNth v) = ![v 1, v 3] := by
    funext i
    fin_cases i <;> rfl
  have h03 : (2 : Fin 3).removeNth ((0 : Fin 3).castSucc.removeNth v) = ![v 1, v 2] := by
    funext i
    fin_cases i <;> rfl
  have h12 : (1 : Fin 3).removeNth ((1 : Fin 3).castSucc.removeNth v) = ![v 0, v 3] := by
    funext i
    fin_cases i <;> rfl
  have h13 : (2 : Fin 3).removeNth ((1 : Fin 3).castSucc.removeNth v) = ![v 0, v 2] := by
    funext i
    fin_cases i <;> rfl
  have h23 : (2 : Fin 3).removeNth ((2 : Fin 3).castSucc.removeNth v) = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  simp only [h01, h02, h03, h12, h13, h23]
  change (1 / 2 : ℝ) *
    (( (η ![v 0, v 1] * η ![v 2, v 3] - η ![v 1, v 0] * η ![v 2, v 3]) -
        (η ![v 0, v 2] * η ![v 1, v 3] - η ![v 2, v 0] * η ![v 1, v 3]) +
        (η ![v 0, v 3] * η ![v 1, v 2] - η ![v 3, v 0] * η ![v 1, v 2])) +
      ((η ![v 1, v 2] * η ![v 0, v 3] - η ![v 2, v 1] * η ![v 0, v 3]) -
        (η ![v 1, v 3] * η ![v 0, v 2] - η ![v 3, v 1] * η ![v 0, v 2])) +
      (η ![v 2, v 3] * η ![v 0, v 1] - η ![v 3, v 2] * η ![v 0, v 1])) = _
  simp only [hTerms]
  ring

/-- The coordinate wedge powers are compatible with changes of frame. -/
theorem coordinateTwoFormPower_pullback (A : E →L[ℝ] F) (η : Form F 2) (k : ℕ) :
    coordinateTwoFormPower (η.compContinuousLinearMap A) k =
      (coordinateTwoFormPower η k).compContinuousLinearMap A := by
  induction k with
  | zero => ext v; rfl
  | succ k ih =>
    rw [coordinateTwoFormPower, coordinateTwoFormPower, ih, coordinateWedgeTwo_pullback]

/-- Exterior differentiation preserves smoothness on open sets. -/
theorem contDiffOn_extDeriv_smooth {n : ℕ} {U : Set E} {η : E → Form E n}
    (hU : IsOpen U) (hη : ContDiffOn ℝ ∞ η U) : ContDiffOn ℝ ∞ (extDeriv η) U := by
  let A : (E →L[ℝ] Form E n) →L[ℝ] Form E (n + 1) := alternatizeUncurryFinCLM ℝ E ℝ
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ η) U := hη.fderiv_of_isOpen hU (by simp)
  change ContDiffOn ℝ ∞ (A ∘ fderiv ℝ η) U
  exact A.contDiff.comp_contDiffOn hD

/-- Wedging a locally exact two-form with a smooth closed form gives a
smooth closed form. -/
theorem coordinateWedgeTwo_smooth_closed_of_locally_exact {n : ℕ} {U : Set E}
    (hU : IsOpen U) (η : E → Form E 2) (β : E → Form E n)
    (hLocal : ∀ x ∈ U, ∃ θ : E → E →L[ℝ] ℝ, ContDiff ℝ ∞ θ ∧
      η =ᶠ[𝓝 x] extDeriv (fun y => ofSubsingleton ℝ E ℝ 0 (θ y)))
    (hβ : ContDiffOn ℝ ∞ β U) (hClosed : ∀ x ∈ U, extDeriv β x = 0) :
    ContDiffOn ℝ ∞ (fun x => coordinateWedgeTwo (η x) (β x)) U ∧
      ∀ x ∈ U, extDeriv (fun y => coordinateWedgeTwo (η y) (β y)) x = 0 := by
  have hStep (x : E) (hx : x ∈ U) : ∃ γ : E → Form E (n + 1),
      ContDiffOn ℝ ∞ γ U ∧ (fun y => coordinateWedgeTwo (η y) (β y)) =ᶠ[𝓝 x] extDeriv γ := by
    obtain ⟨θ, hθ, hEq⟩ := hLocal x hx
    let γ := fun y => coordinateWedgeOne (θ y) (β y)
    refine ⟨γ, coordinateWedgeOne_contDiffOn hθ.contDiffOn hβ, ?_⟩
    filter_upwards [hEq, hU.eventually_mem hx] with y hy hyU
    rw [hy]
    exact (extDeriv_coordinateWedgeOne_of_closed θ β y (hθ.differentiable (by simp) y)
      (hβ.differentiableOn (by simp) y hyU |>.differentiableAt (hU.mem_nhds hyU))
      (hClosed y hyU)).symm
  constructor
  · refine hU.contDiffOn_iff.mpr fun x hx => ?_
    obtain ⟨γ, hγ, hNear⟩ := hStep x hx
    exact ((contDiffOn_extDeriv_smooth hU hγ).contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq hNear
  · intro x hx
    obtain ⟨γ, hγ, hNear⟩ := hStep x hx
    rw [hNear.extDeriv_eq]
    exact extDeriv_extDeriv_apply (hγ.contDiffAt (hU.mem_nhds hx)) (by simp)

/-- The wedge of a smooth closed two-form and a smooth closed form is
smooth and closed. -/
theorem coordinateWedgeTwo_smooth_closed_of_closed [HasContDiffBump E] {n : ℕ} {U : Set E}
    (hU : IsOpen U) (η : E → Form E 2) (β : E → Form E n)
    (hη : ContDiffOn ℝ ∞ η U) (hηClosed : ∀ x ∈ U, extDeriv η x = 0)
    (hβ : ContDiffOn ℝ ∞ β U) (hβClosed : ∀ x ∈ U, extDeriv β x = 0) :
    ContDiffOn ℝ ∞ (fun x => coordinateWedgeTwo (η x) (β x)) U ∧
      ∀ x ∈ U, extDeriv (fun y => coordinateWedgeTwo (η y) (β y)) x = 0 :=
  coordinateWedgeTwo_smooth_closed_of_locally_exact hU η β
    (exists_smooth_localPrimitive_of_closedTwoForm hU η hη hηClosed) hβ hβClosed

/-- Wedge powers of a locally exact two-form are smooth and closed.
Local one-form primitives suffice, since exterior differentiation
is determined on each neighborhood. -/
theorem coordinateTwoFormPower_smooth_closed {U : Set E} (hU : IsOpen U) (η : E → Form E 2)
    (hLocal : ∀ x ∈ U, ∃ θ : E → E →L[ℝ] ℝ, ContDiff ℝ ∞ θ ∧
      η =ᶠ[𝓝 x] extDeriv (fun y => ofSubsingleton ℝ E ℝ 0 (θ y))) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun x => coordinateTwoFormPower (η x) k) U ∧
      ∀ x ∈ U, extDeriv (fun y => coordinateTwoFormPower (η y) k) x = 0 := by
  induction k with
  | zero =>
    refine ⟨contDiffOn_const, fun x _ => ?_⟩
    change extDeriv (fun _ : E => constOfIsEmpty ℝ E (Fin 0) (1 : ℝ)) x = 0
    rw [extDeriv, fderiv_fun_const, ← alternatizeUncurryFinCLM_apply]
    exact map_zero (alternatizeUncurryFinCLM ℝ E ℝ)
  | succ k ih =>
    exact coordinateWedgeTwo_smooth_closed_of_locally_exact hU η
      (fun y => coordinateTwoFormPower (η y) k) hLocal ih.1 ih.2

/-- Smooth closed two-forms have smooth closed wedge powers on open sets. -/
theorem coordinateTwoFormPower_smooth_closed_of_closed [HasContDiffBump E]
    {U : Set E} (hU : IsOpen U) (η : E → Form E 2) (hη : ContDiffOn ℝ ∞ η U)
    (hClosed : ∀ x ∈ U, extDeriv η x = 0) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun x => coordinateTwoFormPower (η x) k) U ∧
      ∀ x ∈ U, extDeriv (fun y => coordinateTwoFormPower (η y) k) x = 0 :=
  coordinateTwoFormPower_smooth_closed hU η
    (exists_smooth_localPrimitive_of_closedTwoForm hU η hη hClosed) k

end

end Uniruledness.AbelianCover
