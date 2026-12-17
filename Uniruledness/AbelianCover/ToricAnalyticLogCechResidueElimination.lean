import Uniruledness.AbelianCover.ToricAnalyticCovectorCocycle

/-!
# Eliminating branch residues from a logarithmic analytic cocycle
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev twist (k : ℤ) := liftCoordinates ⟨0, 0, -k⟩
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)

/-- The logarithmic covector built from a family of branch residue lifts. -/
def toricAnalyticLogCovectorOfResidues (i : MaximalChart) (r : Fin 4 → V → ℂ) (x : V) : Ω :=
  ∑ b, r b x • toricAnalyticBranchDLog i b x

theorem toricAnalyticLogCovectorOfResidues_expression (i : MaximalChart) (W : Set V)
    (r : Fin 4 → V → ℂ) (hr : ∀ b, DifferentiableOn ℂ (r b) W) :
    ToricAnalyticLogExpression i W (toricAnalyticLogCovectorOfResidues i r) 0 r :=
  ⟨differentiableOn_const _, hr, fun x _ => by
    change (∑ b, r b x • toricAnalyticBranchDLog i b x) = 0 + _
    rw [zero_add]⟩

set_option backward.isDefEq.respectTransparency false in
/-- Subtraction of edge cochains commutes with the covector differential. -/
theorem toricAnalyticCovectorCechDOne_sub (d : InvariantDivisor)
    (η ζ : MaximalChart → MaximalChart → V → Ω) (i j l : MaximalChart) :
    toricAnalyticCovectorCechDOne d (η - ζ) i j l =
      toricAnalyticCovectorCechDOne d η i j l - toricAnalyticCovectorCechDOne d ζ i j l := by
  unfold toricAnalyticCovectorCechDOne
  simp only [Pi.sub_apply, toricAnalyticTransportCovector_sub]
  abel

set_option maxHeartbeats 24000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A twisted logarithmic cocycle with the allowed branch residues is
cohomologous to a regular analytic covector cocycle. The correction is
the coboundary of logarithmic vertex forms with holomorphic coefficients. -/
theorem toricAnalyticLogCechOne_exists_regular_representative_with_support
    (k : ℤ) (hk : 0 ≤ k) (B : Finset (Fin 4))
    (η p : MaximalChart → MaximalChart → V → Ω)
    (r : MaximalChart → MaximalChart → Fin 4 → V → ℂ)
    (h : ∀ i j, ToricAnalyticLogExpression i (overlap i {i, j}) (η i j) (p i j) (r i j))
    (hClosed : ∀ i j l, EqOn (toricAnalyticCovectorCechDOne (twist k) η i j l) 0
      (overlap i {i, j, l} ∩ toricAnalyticUnbranchedCoordinates i))
    (hZero : ∀ b, k = 0 ∨ b ∉ B → ∀ i j, EqOn (r i j b) 0 (toricAnalyticBranchOnIntersection b i {i, j})) :
    ∃ (u : MaximalChart → Fin 4 → V → ℂ) (v : MaximalChart → MaximalChart → V → Ω),
      (∀ i b, Differentiable ℂ (u i b)) ∧
      (∀ i b, b ∉ B → u i b = 0) ∧
      (∀ i j, DifferentiableOn ℂ (v i j) (overlap i {i, j})) ∧
      (∀ i j l, EqOn (toricAnalyticCovectorCechDOne (twist k) v i j l) 0 (overlap i {i, j, l})) ∧
      ∀ i j, EqOn (η i j)
        (v i j + toricAnalyticCovectorCechDZero (twist k) (fun i => toricAnalyticLogCovectorOfResidues i (u i)) i j)
        (overlap i {i, j} ∩ toricAnalyticUnbranchedCoordinates i) := by
  have hR := toricAnalyticLogCechOne_residue_closed (twist k) η p r h hClosed
  have hPrimitive (b : Fin 4) : ∃ f : MaximalChart → V → ℂ, (∀ i, Differentiable ℂ (f i)) ∧
      (b ∉ B → f = 0) ∧
      ∀ i j, EqOn (r i j b) (toricAnalyticFrameCechDZero (twist k) f i j)
        (toricAnalyticBranchOnIntersection b i {i, j}) := by
    by_cases hK : k = 0 ∨ b ∉ B
    · refine ⟨0, fun _ => differentiable_const _, fun _ => rfl, fun i j x hx => ?_⟩
      rw [hZero b hK i j hx]
      change (0 : ℂ) = toricAnalyticTransportFrame (twist k) i j 0 x - 0
      simp [toricAnalyticTransportFrame]
    · have hk' : 0 < k := lt_of_le_of_ne hk (fun he => hK (Or.inl he.symm))
      obtain ⟨f, hf, he⟩ := hBranchNegativeAnalyticResidueCech_exact_one_of_lifts b k hk'
        (fun i j => r i j b) (fun i j => (h i j).2.1 b)
        (fun i j l x hx hxB => hR b i j l ⟨hx, hxB⟩)
      exact ⟨f, hf, fun hb => (hK (Or.inr hb)).elim, fun i j x hx => he i j x hx.1 hx.2⟩
  choose f hf hSupp hEq using hPrimitive
  let u := fun i b => f b i
  let g := fun i => toricAnalyticLogCovectorOfResidues i (u i)
  let Δη := toricAnalyticCovectorCechDZero (twist k) g
  let η' := η - Δη
  have hReg (i j : MaximalChart) : ∃ v : V → Ω, DifferentiableOn ℂ v (overlap i {i, j}) ∧
      EqOn (η' i j) v (overlap i {i, j} ∩ toricAnalyticUnbranchedCoordinates i) := by
    have hA (l m : MaximalChart) : ToricAnalyticLogExpression l (overlap l {i, j}) (g l) 0 (u l) :=
      toricAnalyticLogCovectorOfResidues_expression l _ (u l) (fun b => (hf b l).differentiableOn)
    obtain ⟨q, hQ⟩ := (hA j i).transport (twist k) i j {i, j} (by simp)
    have hD := hQ.sub (hA i j)
    have hη' := (h i j).sub hD
    apply hη'.exists_regular_of_residue_zero
    intro b x hx
    have he := hEq b i j hx
    change r i j b x = toricAnalyticTransportFrame (twist k) i j (u j b) x - u i b x at he
    change r i j b x - (toricAnalyticTransportFrame (twist k) i j (u j b) x - u i b x) = 0
    rw [he, sub_self]
  choose v hv hV using hReg
  refine ⟨u, v, fun i b => hf b i, fun i b hn => congrFun (hSupp b hn) i, hv, ?_, ?_⟩
  · intro i j l
    let J : Finset MaximalChart := {i, j, l}
    have hDiff : DifferentiableOn ℂ (toricAnalyticCovectorCechDOne (twist k) v i j l) (overlap i J) :=
      ((toricAnalyticTransportCovector_differentiableOn (twist k) i j J (by simp [J])
        ((hv j l).mono (toricCechPuncturedCoordinates_mono j (by simp [J])))).sub
        ((hv i l).mono (toricCechPuncturedCoordinates_mono i (by simp [J])))).add
          ((hv i j).mono (toricCechPuncturedCoordinates_mono i (by simp [J])))
    apply continuousOn_eqOn_of_dense_normed (toricAnalyticUnbranchedCoordinates_dense i)
      (isOpen_puncturedCoordinates _) hDiff.continuousOn continuousOn_const
    intro x hx
    have hY := toricAnalyticVertexCoordinates_mapsTo_unbranched i j J (by simp [J]) hx
    have hVH₁ := hV j l ⟨toricCechPuncturedCoordinates_mono j (by simp [J]) hY.1, hY.2⟩
    have hVH₂ := hV i l ⟨toricCechPuncturedCoordinates_mono i (by simp [J]) hx.1, hx.2⟩
    have hVH₃ := hV i j ⟨toricCechPuncturedCoordinates_mono i (by simp [J]) hx.1, hx.2⟩
    have he : toricAnalyticCovectorCechDOne (twist k) v i j l x =
        toricAnalyticCovectorCechDOne (twist k) η' i j l x := by
      unfold toricAnalyticCovectorCechDOne toricAnalyticTransportCovector
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [← hVH₁, ← hVH₂, ← hVH₃]
    change toricAnalyticCovectorCechDOne (twist k) v i j l x = 0
    rw [he, toricAnalyticCovectorCechDOne_sub]
    exact sub_eq_zero.mpr ((hClosed i j l hx).trans
      (toricAnalyticCovectorCechDOne_comp_zero (twist k) g i j l hx.1).symm)
  · intro i j x hx
    have he := hV i j hx
    change η i j x - Δη i j x = v i j x at he
    change η i j x = v i j x + Δη i j x
    rw [← he, sub_add_cancel]

set_option maxHeartbeats 24000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A twisted logarithmic cocycle with the allowed branch residues is
cohomologous to a regular analytic covector cocycle. The correction is
the coboundary of logarithmic vertex forms with holomorphic coefficients. -/
theorem toricAnalyticLogCechOne_exists_regular_representative
    (k : ℤ) (hk : 0 ≤ k)
    (η p : MaximalChart → MaximalChart → V → Ω)
    (r : MaximalChart → MaximalChart → Fin 4 → V → ℂ)
    (h : ∀ i j, ToricAnalyticLogExpression i (overlap i {i, j}) (η i j) (p i j) (r i j))
    (hClosed : ∀ i j l, EqOn (toricAnalyticCovectorCechDOne (twist k) η i j l) 0
      (overlap i {i, j, l} ∩ toricAnalyticUnbranchedCoordinates i))
    (hZero : k = 0 → ∀ i j b, EqOn (r i j b) 0 (toricAnalyticBranchOnIntersection b i {i, j})) :
    ∃ (u : MaximalChart → Fin 4 → V → ℂ) (v : MaximalChart → MaximalChart → V → Ω),
      (∀ i b, Differentiable ℂ (u i b)) ∧
      (∀ i j, DifferentiableOn ℂ (v i j) (overlap i {i, j})) ∧
      (∀ i j l, EqOn (toricAnalyticCovectorCechDOne (twist k) v i j l) 0 (overlap i {i, j, l})) ∧
      ∀ i j, EqOn (η i j)
        (v i j + toricAnalyticCovectorCechDZero (twist k) (fun i => toricAnalyticLogCovectorOfResidues i (u i)) i j)
        (overlap i {i, j} ∩ toricAnalyticUnbranchedCoordinates i) := by
  obtain ⟨u, v, hu, _, hv, hClosedV, he⟩ := toricAnalyticLogCechOne_exists_regular_representative_with_support
    k hk Finset.univ η p r h hClosed (by
      intro b hb
      rcases hb with hK | hn
      · exact fun i j => hZero hK i j b
      · exact (hn (Finset.mem_univ b)).elim)
  exact ⟨u, v, hu, hv, hClosedV, he⟩

end

end Uniruledness.AbelianCover
