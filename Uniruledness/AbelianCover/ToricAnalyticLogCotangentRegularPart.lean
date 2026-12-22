import Uniruledness.AbelianCover.ToricAnalyticLogCotangentResidues
import Uniruledness.AbelianCover.DenseHolomorphicExtension

/-!
# Removing the lifted residues leaves a regular analytic covector
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev β (i : MaximalChart) (b : Fin 4) := toricAnalyticBranchCoefficient b i
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)

set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- After subtracting holomorphic lifts of the actual residues times the
branch logarithmic differentials, the remainder extends holomorphically
over every branch of the intersection. -/
theorem toricAnalyticLogExpression_exists_regularPart
    (i : MaximalChart) (J : Finset MaximalChart) (η : V → Ω)
    (r : Fin 4 → V → ℂ)
    (hr : ∀ b, DifferentiableOn ℂ (r b) (overlap i J))
    (hLocal : ∀ x ∈ overlap i J,
      ∃ (W : Set V) (p : V → Ω) (s : Fin 4 → V → ℂ),
        IsOpen W ∧ x ∈ W ∧ W ⊆ overlap i J ∧ ToricAnalyticLogExpression i W η p s ∧
          ∀ b, EqOn (s b) (r b) (W ∩ {z | β i b z = 0})) :
    ∃ p : V → Ω, ToricAnalyticLogExpression i (overlap i J) η p r := by
  let E := fun x => η x - ∑ b, r b x • toricAnalyticBranchDLog i b x
  have hExt (x : V) (hx : x ∈ overlap i J) :
      ∃ (W : Set V) (g : V → Ω), IsOpen W ∧ x ∈ W ∧ W ⊆ overlap i J ∧
        DifferentiableOn ℂ g W ∧ EqOn g E (W ∩ toricAnalyticUnbranchedCoordinates i) := by
    obtain ⟨W, p, s, hW, hxW, hSub, hp, hResidue⟩ := hLocal x hx
    have hD (b : Fin 4) :
        ∃ g : V → ℂ, DifferentiableOn ℂ g W ∧ EqOn (s b - r b) (β i b * g) W :=
      hBranchPolynomialSection_holomorphic_division i b hW ((hp.2.1 b).sub ((hr b).mono hSub))
        fun z hz hβ => sub_eq_zero.mpr (hResidue b ⟨hz, hβ⟩)
    choose g hg hEq using hD
    let G := fun z => p z + ∑ b, g b z • fderiv ℂ (β i b) z
    have hG : DifferentiableOn ℂ G W := by
      apply hp.1.fun_add
      apply DifferentiableOn.fun_sum
      intro b _
      exact (hg b).fun_smul (fun z _ => ((complexPolynomial_analyticAt
        (hBranchPolynomialSection ℂ i b) z).fderiv.differentiableAt).differentiableWithinAt)
    refine ⟨W, G, hW, hxW, hSub, hG, fun z hz => ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    have he := congrArg (fun L : Ω => L v) (hp.2.2 hz)
    have hTerm (b : Fin 4) :
        g b z * fderiv ℂ (β i b) z v =
          s b z * toricAnalyticBranchDLog i b z v - r b z * toricAnalyticBranchDLog i b z v := by
      have hgEq := hEq b hz.1
      change s b z - r b z = β i b z * g b z at hgEq
      rw [← sub_mul, hgEq]
      simp only [toricAnalyticBranchDLog, smul_apply, smul_eq_mul]
      change _ = (β i b z * g b z) * ((β i b z)⁻¹ * fderiv ℂ (β i b) z v)
      field_simp [show β i b z ≠ 0 from hz.2 b]
    simp only [G, E, add_apply, sub_apply, sum_apply, smul_apply, smul_eq_mul,
      hTerm, Finset.sum_sub_distrib] at he ⊢
    rw [he]
    abel
  obtain ⟨p, hp, hP⟩ := exists_holomorphic_extension_of_local_dense_extensions_normed
    (toricAnalyticUnbranchedCoordinates_dense i) E hExt
  refine ⟨p, hp, hr, fun x hx => ?_⟩
  have he := hP hx
  change p x = η x - ∑ b, r b x • toricAnalyticBranchDLog i b x at he
  change η x = p x + ∑ b, r b x • toricAnalyticBranchDLog i b x
  rw [he, sub_add_cancel]

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A locally logarithmic cotangent form on an actual toric intersection
has a global expression with holomorphic coefficients on that intersection. -/
theorem toricAnalyticLogExpression_exists_on_intersection
    (i : MaximalChart) (J : Finset MaximalChart) (η : V → Ω)
    (hLocal : ∀ x ∈ overlap i J,
      ∃ (W : Set V) (p : V → Ω) (r : Fin 4 → V → ℂ),
        IsOpen W ∧ x ∈ W ∧ W ⊆ overlap i J ∧ ToricAnalyticLogExpression i W η p r) :
    ∃ (p : V → Ω) (r : Fin 4 → V → ℂ), ToricAnalyticLogExpression i (overlap i J) η p r := by
  obtain ⟨r, hr, hUnique⟩ := toricAnalyticLogExpression_exists_residues i J η hLocal
  choose R hR hLift using fun b => (hr b).exists_extension
  obtain ⟨p, hp⟩ := toricAnalyticLogExpression_exists_regularPart i J η R hR (by
    intro x hx
    obtain ⟨W, p, s, hW, hX, hSub, hp⟩ := hLocal x hx
    exact ⟨W, p, s, hW, hX, hSub, hp, fun b z hz =>
      ((hUnique W p s hW hSub hp b) hz).symm.trans ((hLift b) ⟨hSub hz.1, hz.2⟩).symm⟩)
  exact ⟨p, R, hp⟩

end

end Uniruledness.AbelianCover
