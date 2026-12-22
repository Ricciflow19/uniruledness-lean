import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Differentials of locally invertible coordinate evaluations
-/

namespace Uniruledness.AbelianCover

open Filter
open scoped Topology

private abbrev V (n : ℕ) := Fin n → ℂ

set_option maxHeartbeats 2500000 in
/-- If a holomorphic coordinate map has a differentiable left inverse
locally, the differentials of all its coordinates span the cotangent
space. -/
theorem coordinateDifferentials_span_of_eventually_leftInverse {n : ℕ}
    {D : V n → V n × V n} {E : V n × V n → V n} {x : V n}
    (hD : DifferentiableAt ℂ D x) (hE : DifferentiableAt ℂ E (D x))
    (hInv : E ∘ D =ᶠ[𝓝 x] id) (S : Submodule ℂ (V n →L[ℂ] ℂ))
    (h₁ : ∀ j, fderiv ℂ (fun y => (D y).1 j) x ∈ S)
    (h₂ : ∀ j, fderiv ℂ (fun y => (D y).2 j) x ∈ S) : S = ⊤ := by
  classical
  let A := fderiv ℂ D x
  let B := fderiv ℂ E (D x)
  have hBA : B.comp A = ContinuousLinearMap.id ℂ (V n) := by
    change (fderiv ℂ E (D x)).comp (fderiv ℂ D x) = _
    rw [← fderiv_comp x hE hD, hInv.fderiv_eq, fderiv_id]
  apply top_unique
  intro ω _
  let c₁ (j : Fin n) := ω (B ((Pi.single j (1 : ℂ) : V n), 0))
  let c₂ (j : Fin n) := ω (B (0, (Pi.single j (1 : ℂ) : V n)))
  let d₁ (j : Fin n) := fderiv ℂ (fun y => (D y).1 j) x
  let d₂ (j : Fin n) := fderiv ℂ (fun y => (D y).2 j) x
  have hD₁ (j : Fin n) (v : V n) : d₁ j v = (A v).1 j := by
    dsimp only [d₁, A]
    rw [fderiv_apply hD.fst j, fderiv.fst hD]
    rfl
  have hD₂ (j : Fin n) (v : V n) : d₂ j v = (A v).2 j := by
    dsimp only [d₂, A]
    rw [fderiv_apply hD.snd j, fderiv.snd hD]
    rfl
  have hEq : ω = (∑ j, c₁ j • d₁ j) + ∑ j, c₂ j • d₂ j := by
    apply ContinuousLinearMap.ext
    intro v
    let z := A v
    let w₁ (j : Fin n) : V n × V n := (Pi.single j (1 : ℂ), 0)
    let w₂ (j : Fin n) : V n × V n := (0, Pi.single j (1 : ℂ))
    have hZ : (∑ j, z.1 j • w₁ j) + (∑ j, z.2 j • w₂ j) = z := by
      apply Prod.ext
      · simp [w₁, w₂, Prod.fst_sum, ← Pi.single_smul, Finset.univ_sum_single]
      · simp [w₁, w₂, Prod.snd_sum, ← Pi.single_smul, Finset.univ_sum_single]
    have hv : B z = v := DFunLike.congr_fun hBA v
    conv_lhs => rw [← hv, ← hZ, map_add, map_sum, map_sum, map_add, map_sum, map_sum]
    simp only [add_apply, sum_apply, smul_apply, hD₁, hD₂, map_smul, smul_eq_mul]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl (fun j _ => mul_comm _ _))
      (Finset.sum_congr rfl (fun j _ => mul_comm _ _))
  rw [hEq]
  exact S.add_mem (S.sum_mem (fun j _ => S.smul_mem _ (h₁ j)))
    (S.sum_mem (fun j _ => S.smul_mem _ (h₂ j)))

end Uniruledness.AbelianCover
