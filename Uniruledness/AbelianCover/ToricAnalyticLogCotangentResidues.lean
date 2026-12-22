import Uniruledness.AbelianCover.ToricAnalyticBranchResidueUniqueness
import Uniruledness.AbelianCover.ToricAnalyticBranchResidueLifting

/-!
# Gluing and lifting analytic residues on toric intersections
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev β (i : MaximalChart) (b : Fin 4) := toricAnalyticBranchCoefficient b i
private abbrev domain (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)

/-- The polynomial branch complement in vertex coordinates. -/
def toricAnalyticUnbranchedCoordinates (i : MaximalChart) : Set V :=
  {x | ∀ b, β i b x ≠ 0}

theorem toricAnalyticUnbranchedCoordinates_dense (i : MaximalChart) :
    Dense (toricAnalyticUnbranchedCoordinates i) := by
  apply (toricComplexBranchComplement_dense.preimage (toricComplexVertexMap_openEmbedding i).isOpenMap).mono
  intro x hx b
  exact (toricComplexBranchComplement_chart i _ (toricComplexVertexMap_schemePoint i) x).mp hx b

/-- A local expression of a logarithmic covector using holomorphic
coefficients for the polynomial branch differentials. -/
def ToricAnalyticLogExpression (i : MaximalChart) (W : Set V) (η p : V → Ω)
    (r : Fin 4 → V → ℂ) : Prop :=
  DifferentiableOn ℂ p W ∧ (∀ b, DifferentiableOn ℂ (r b) W) ∧
    EqOn η (fun x => p x + ∑ b, r b x • toricAnalyticBranchDLog i b x)
      (W ∩ toricAnalyticUnbranchedCoordinates i)

set_option maxHeartbeats 11500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The residue restrictions of two local expressions agree. -/
theorem ToricAnalyticLogExpression.residue_eq
    {i : MaximalChart} {U W : Set V} (hU : IsOpen U) (hW : IsOpen W)
    {η p q : V → Ω} {r s : Fin 4 → V → ℂ}
    (hp : ToricAnalyticLogExpression i U η p r) (hq : ToricAnalyticLogExpression i W η q s)
    (b : Fin 4) :
    EqOn (r b) (s b) ((U ∩ W) ∩ {x | β i b x = 0}) := by
  have h := toricAnalyticBranchResidue_zero_of_zero_expression i (U ∩ W) (hU.inter hW)
    (p - q) (fun c => r c - s c)
    ((hp.1.continuousOn.mono inter_subset_left).sub (hq.1.continuousOn.mono inter_subset_right))
    (fun c => ((hp.2.1 c).continuousOn.mono inter_subset_left).sub
      ((hq.2.1 c).continuousOn.mono inter_subset_right)) ?_ b
  · intro x hx
    exact sub_eq_zero.mp (h hx)
  · intro x hx hUnram
    have he := (hp.2.2 ⟨hx.1, hUnram⟩).symm.trans (hq.2.2 ⟨hx.2, hUnram⟩)
    apply ContinuousLinearMap.ext
    intro v
    have hv := congrArg (fun L : Ω => L v) he
    simp only [Pi.sub_apply, add_apply, sub_apply, sum_apply, smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, zero_apply] at hv ⊢
    linear_combination hv

set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A logarithmic form on a toric intersection determines residue
functions locally holomorphic in the ambient branch coordinates. -/
theorem toricAnalyticLogExpression_exists_residues
    (i : MaximalChart) (J : Finset MaximalChart) (η : V → Ω)
    (hLocal : ∀ x ∈ domain i J,
      ∃ (W : Set V) (p : V → Ω) (r : Fin 4 → V → ℂ),
        IsOpen W ∧ x ∈ W ∧ W ⊆ domain i J ∧ ToricAnalyticLogExpression i W η p r) :
    ∃ r : Fin 4 → V → ℂ,
      (∀ b, toricAnalyticBranchLocallyHolomorphic b i J (r b)) ∧
      ∀ (W : Set V) (p : V → Ω) (s : Fin 4 → V → ℂ), IsOpen W → W ⊆ domain i J →
        ToricAnalyticLogExpression i W η p s →
        ∀ b, EqOn (r b) (s b) (W ∩ {x | β i b x = 0}) := by
  classical
  let D := domain i J
  choose W p r hW hxW hSub hExp using fun x : D => hLocal x.val x.property
  let R (b : Fin 4) (x : V) := if hx : x ∈ D then r ⟨x, hx⟩ b x else 0
  have hR (O : Set V) (q : V → Ω) (s : Fin 4 → V → ℂ) (hO : IsOpen O) (hOD : O ⊆ D)
      (hQ : ToricAnalyticLogExpression i O η q s) (b : Fin 4) :
      EqOn (R b) (s b) (O ∩ {x | β i b x = 0}) := by
    intro x hx
    let z : D := ⟨x, hOD hx.1⟩
    rw [show R b x = r z b x from dite_eq_left (hOD hx.1)]
    exact (hExp z).residue_eq (hW z) hO hQ b ⟨⟨hxW z, hx.1⟩, hx.2⟩
  refine ⟨R, fun b x hx => ?_, hR⟩
  let z : D := ⟨x, hx⟩
  exact ⟨W z, r z b, hW z, hxW z, hSub z, (hExp z).2.1 b,
    (hR (W z) (p z) (r z) (hW z) (hSub z) (hExp z) b).symm⟩

end

end Uniruledness.AbelianCover
