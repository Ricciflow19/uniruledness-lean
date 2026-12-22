import Uniruledness.AbelianCover.ToricAnalyticLogCotangentTransport

/-!
# Residues of analytic logarithmic Čech cochains
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev β (i : MaximalChart) (b : Fin 4) := toricAnalyticBranchCoefficient b i
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)

theorem ToricAnalyticLogExpression.mono
    {i : MaximalChart} {U W : Set V} {η p : V → Ω} {r : Fin 4 → V → ℂ}
    (h : ToricAnalyticLogExpression i U η p r) (hWU : W ⊆ U) :
    ToricAnalyticLogExpression i W η p r :=
  ⟨h.1.mono hWU, fun b => (h.2.1 b).mono hWU, h.2.2.mono (inter_subset_inter_left _ hWU)⟩

theorem ToricAnalyticLogExpression.congr
    {i : MaximalChart} {U : Set V} {η η' p : V → Ω} {r : Fin 4 → V → ℂ}
    (h : ToricAnalyticLogExpression i U η p r) (he : EqOn η' η (U ∩ toricAnalyticUnbranchedCoordinates i)) :
    ToricAnalyticLogExpression i U η' p r :=
  ⟨h.1, h.2.1, he.trans h.2.2⟩

set_option backward.isDefEq.respectTransparency false in
theorem ToricAnalyticLogExpression.sub
    {i : MaximalChart} {U : Set V} {η ζ p q : V → Ω} {r s : Fin 4 → V → ℂ}
    (hη : ToricAnalyticLogExpression i U η p r) (hζ : ToricAnalyticLogExpression i U ζ q s) :
    ToricAnalyticLogExpression i U (η - ζ) (p - q) (r - s) := by
  refine ⟨hη.1.sub hζ.1, fun b => (hη.2.1 b).sub (hζ.2.1 b), fun x hx => ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have he := congrArg (fun L : Ω => L v) (hη.2.2 hx)
  have hf := congrArg (fun L : Ω => L v) (hζ.2.2 hx)
  simp only [Pi.sub_apply, add_apply, sub_apply, sum_apply, smul_apply, smul_eq_mul,
    sub_mul, Finset.sum_sub_distrib] at he hf ⊢
  rw [he, hf]
  abel

set_option backward.isDefEq.respectTransparency false in
theorem ToricAnalyticLogExpression.add
    {i : MaximalChart} {U : Set V} {η ζ p q : V → Ω} {r s : Fin 4 → V → ℂ}
    (hη : ToricAnalyticLogExpression i U η p r) (hζ : ToricAnalyticLogExpression i U ζ q s) :
    ToricAnalyticLogExpression i U (η + ζ) (p + q) (r + s) := by
  refine ⟨hη.1.add hζ.1, fun b => (hη.2.1 b).add (hζ.2.1 b), fun x hx => ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have he := congrArg (fun L : Ω => L v) (hη.2.2 hx)
  have hf := congrArg (fun L : Ω => L v) (hζ.2.2 hx)
  simp only [Pi.add_apply, add_apply, sum_apply, smul_apply, smul_eq_mul,
    add_mul, Finset.sum_add_distrib] at he hf ⊢
  rw [he, hf]
  abel

set_option backward.isDefEq.respectTransparency false in
theorem ToricAnalyticLogExpression.exists_regular_of_residue_zero
    {i : MaximalChart} {J : Finset MaximalChart} {η p : V → Ω} {r : Fin 4 → V → ℂ}
    (h : ToricAnalyticLogExpression i (overlap i J) η p r)
    (hr : ∀ b, EqOn (r b) 0 (toricAnalyticBranchOnIntersection b i J)) :
    ∃ g : V → Ω, DifferentiableOn ℂ g (overlap i J) ∧
      EqOn η g (overlap i J ∩ toricAnalyticUnbranchedCoordinates i) := by
  have h₀ (b : Fin 4) : DifferentiableOn ℂ ((0 : Fin 4 → V → ℂ) b) (overlap i J) := differentiableOn_const _
  obtain ⟨g, hg⟩ := toricAnalyticLogExpression_exists_regularPart i J η 0 h₀
    (fun _ hx => ⟨overlap i J, p, r, isOpen_puncturedCoordinates _, hx, Subset.rfl, h, hr⟩)
  refine ⟨g, hg.1, fun x hx => ?_⟩
  have he := hg.2.2 hx
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun L : Ω => L v) he
  simpa only [Pi.zero_apply, add_apply, sum_apply, smul_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero,
    add_zero] using hv

/-- The degree-zero coboundary in the analytic covector frames. -/
def toricAnalyticCovectorCechDZero (d : InvariantDivisor) (a : MaximalChart → V → Ω)
    (i j : MaximalChart) : V → Ω :=
  toricAnalyticTransportCovector d i j (a j) - a i

/-- The degree-one coboundary in the analytic covector frames. -/
def toricAnalyticCovectorCechDOne (d : InvariantDivisor) (a : MaximalChart → MaximalChart → V → Ω)
    (i j l : MaximalChart) : V → Ω :=
  toricAnalyticTransportCovector d i j (a j l) - a i l + a i j

set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A logarithmic edge cocycle has residue edge cocycles in their
scalar Cartier frames. -/
theorem toricAnalyticLogCechOne_residue_closed
    (d : InvariantDivisor) (η p : MaximalChart → MaximalChart → V → Ω)
    (r : MaximalChart → MaximalChart → Fin 4 → V → ℂ)
    (h : ∀ i j, ToricAnalyticLogExpression i (overlap i {i, j}) (η i j) (p i j) (r i j))
    (hClosed : ∀ i j l, EqOn (toricAnalyticCovectorCechDOne d η i j l) 0
      (overlap i {i, j, l} ∩ toricAnalyticUnbranchedCoordinates i)) :
    ∀ b i j l, EqOn (toricAnalyticFrameCechDOne d (fun i j => r i j b) i j l) 0
      (toricAnalyticBranchOnIntersection b i {i, j, l}) := by
  intro b i j l
  let J : Finset MaximalChart := {i, j, l}
  obtain ⟨q, hQ⟩ := ((h j l).mono (toricCechPuncturedCoordinates_mono j (show {j, l} ⊆ J by simp [J]))).transport
    d i j J (by simp [J])
  have hIL := (h i l).mono (toricCechPuncturedCoordinates_mono i (show {i, l} ⊆ J by simp [J]))
  have hIJ := (h i j).mono (toricCechPuncturedCoordinates_mono i (show {i, j} ⊆ J by simp [J]))
  have hRes := (hQ.sub hIL).add hIJ
  apply toricAnalyticBranchResidue_zero_of_zero_expression i (overlap i J) (isOpen_puncturedCoordinates _)
    _ _ hRes.1.continuousOn (fun b => (hRes.2.1 b).continuousOn)
  intro x hx hxD
  exact (hRes.2.2 ⟨hx, hxD⟩).symm.trans (hClosed i j l ⟨hx, hxD⟩)

end

end Uniruledness.AbelianCover
