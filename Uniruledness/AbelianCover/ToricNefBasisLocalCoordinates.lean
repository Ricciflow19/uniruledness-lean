import Uniruledness.AbelianCover.ToricNefBasisSectionWeights
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Local coordinate systems of the three nef toric basis bundles
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

private abbrev V := Fin 3 → ℂ
abbrev ToricNefWeightIndex := MaximalChart ⊕ (MaximalChart × Fin 3)

/-- Vertex and feasible first-edge weights of a basis bundle. -/
def toricNefWeight (k : Fin 3) : ToricNefWeightIndex → Character
  | Sum.inl i => toricNefBasisVertexWeight k i
  | Sum.inr (i,r) => toricNefBasisEdgeWeight k i r

abbrev ToricNefSectionIndex (k : Fin 3) := {j : ToricNefWeightIndex // toricNefBasisWeightFeasible k (toricNefWeight k j)}

/-- Local exponent of the same global weight in a chosen chart frame. -/
def toricNefLocalExponent (k : Fin 3) (i : MaximalChart) (j : ToricNefSectionIndex k) (r : Fin 3) : ℕ :=
  (rayPairing (chartFacet i r) (toricNefWeight k j + divisorLocalCharacter (toricNefBasisDivisor k) i)).toNat

/-- The polynomial monomial sections in a chosen affine chart. -/
def toricNefLocalSections (k : Fin 3) (i : MaximalChart) (z : V) (j : ToricNefSectionIndex k) : ℂ :=
  ∏ r : Fin 3, z r ^ toricNefLocalExponent k i j r

/-- A distinguished global section is identically one in its own chart frame. -/
def toricNefVertexSectionIndex (k : Fin 3) (i : MaximalChart) : ToricNefSectionIndex k :=
  ⟨Sum.inl i,toricNefBasisVertexWeight_feasible k i⟩

theorem toricNefLocalSections_vertex (k : Fin 3) (i : MaximalChart) (z : V) :
    toricNefLocalSections k i z (toricNefVertexSectionIndex k i) = 1 := by
  have h (r : Fin 3) : toricNefLocalExponent k i (toricNefVertexSectionIndex k i) r = 0 := by
    simp [toricNefLocalExponent,toricNefVertexSectionIndex,toricNefWeight,toricNefBasisVertexWeight]
  simp [toricNefLocalSections,h]

/-- Whenever a first-edge weight is feasible, its chart polynomial is
the corresponding affine coordinate. -/
theorem toricNefLocalSections_edge (k : Fin 3) (i : MaximalChart) (r : Fin 3)
    (h : toricNefBasisWeightFeasible k (toricNefBasisEdgeWeight k i r)) (z : V) :
    toricNefLocalSections k i z ⟨Sum.inr (i,r),h⟩ = z r := by
  classical
  have he (j : Fin 3) : toricNefLocalExponent k i ⟨Sum.inr (i,r),h⟩ j = if r = j then 1 else 0 := by
    unfold toricNefLocalExponent
    change (rayPairing (chartFacet i j) (toricNefBasisVertexWeight k i + dualCharacter i r +
      divisorLocalCharacter (toricNefBasisDivisor k) i)).toNat = _
    rw [toricNefBasisVertexWeight, neg_add_eq_sub, sub_add_cancel, dualCharacter_pairing]
    split <;> simp
  simp [toricNefLocalSections,he,pow_ite]

/-- Every coordinate system is a holomorphic map from affine space. -/
theorem toricNefLocalSections_analyticAt (k : Fin 3) (i : MaximalChart) (z : V) :
    AnalyticAt ℂ (toricNefLocalSections k i) z := by
  apply analyticAt_pi_iff.mpr
  intro j
  have h (r : Fin 3) : AnalyticAt ℂ (fun x : V => x r ^ toricNefLocalExponent k i j r) z :=
    ((ContinuousLinearMap.proj r : V →L[ℂ] ℂ).analyticAt z).pow _
  simpa only [toricNefLocalSections] using Finset.univ.analyticAt_fun_prod (fun r _ => h r)

/-- The three local linear systems have jointly injective differential
at every point of every affine vertex chart. -/
theorem toricNefLocalSections_jointlyImmersive (i : MaximalChart) (z v : V) (hv : v ≠ 0) :
    ∃ k : Fin 3, fderiv ℂ (toricNefLocalSections k i) z v ≠ 0 := by
  by_contra! hZero
  apply hv
  ext r
  obtain ⟨k,hk⟩ := exists_toricNefBasisEdgeWeight_feasible i r
  let j : ToricNefSectionIndex k := ⟨Sum.inr (i,r),hk⟩
  let π : (ToricNefSectionIndex k → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have hFun : π ∘ toricNefLocalSections k i = fun y : V => y r := by
    funext y
    exact toricNefLocalSections_edge k i r hk y
  have hD := π.hasFDerivAt.comp z (toricNefLocalSections_analyticAt k i z).differentiableAt.hasFDerivAt
  rw [hFun] at hD
  have hF := hD.fderiv
  rw [show fderiv ℂ (fun y : V => y r) z = ContinuousLinearMap.proj r from
    (ContinuousLinearMap.proj r : V →L[ℂ] ℂ).hasFDerivAt.fderiv] at hF
  have hApply := DFunLike.congr_fun hF v
  change v r = π (fderiv ℂ (toricNefLocalSections k i) z v) at hApply
  rw [hZero k,map_zero] at hApply
  exact hApply

end
end Uniruledness.AbelianCover
