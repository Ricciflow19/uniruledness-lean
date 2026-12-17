import Uniruledness.AbelianCover.ToricAnalyticLogCechResidueElimination
import Uniruledness.AbelianCover.ToricAnalyticRegularCotangentZero

/-!
# Vanishing of compatible logarithmic analytic covectors
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)
private abbrev twist (k : ℤ) := liftCoordinates ⟨0, 0, -k⟩

set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Vertex residue functions satisfy the scalar Cartier transition
whenever their logarithmic covectors satisfy the cotangent transition. -/
theorem toricAnalyticLogCechZero_residue_closed
    (d : InvariantDivisor) (η p : MaximalChart → V → Ω) (r : MaximalChart → Fin 4 → V → ℂ)
    (h : ∀ i, ToricAnalyticLogExpression i (overlap i {i}) (η i) (p i) (r i))
    (hClosed : ∀ i j, EqOn (toricAnalyticCovectorCechDZero d η i j) 0
      (overlap i {i, j} ∩ toricAnalyticUnbranchedCoordinates i)) :
    ∀ b i j, EqOn (toricAnalyticFrameCechDZero d (fun i => r i b) i j) 0
      (toricAnalyticBranchOnIntersection b i {i, j}) := by
  intro b i j
  let J : Finset MaximalChart := {i, j}
  obtain ⟨q, hQ⟩ := ((h j).mono (toricCechPuncturedCoordinates_mono j (show {j} ⊆ J by simp [J]))).transport
    d i j J (by simp [J])
  have hI := (h i).mono (toricCechPuncturedCoordinates_mono i (show {i} ⊆ J by simp [J]))
  have hRes := hQ.sub hI
  apply toricAnalyticBranchResidue_zero_of_zero_expression i (overlap i J) (isOpen_puncturedCoordinates _)
    _ _ hRes.1.continuousOn (fun b => (hRes.2.1 b).continuousOn)
  intro x hx hxD
  exact (hRes.2.2 ⟨hx, hxD⟩).symm.trans (hClosed i j ⟨hx, hxD⟩)

set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The only compatible logarithmic covector in the indicated
nonpositive twist is zero. At zero twist the branch residue values
must already vanish, as they do for the trivial character. -/
theorem toricAnalyticLogCechZero_eq_zero
    (k : ℤ) (hk : 0 ≤ k) (η p : MaximalChart → V → Ω) (r : MaximalChart → Fin 4 → V → ℂ)
    (h : ∀ i, ToricAnalyticLogExpression i (overlap i {i}) (η i) (p i) (r i))
    (hAllowed : k = 0 → ∀ b i, EqOn (r i b) 0 (toricAnalyticBranchOnIntersection b i {i}))
    (hClosed : ∀ i j, EqOn (toricAnalyticCovectorCechDZero (twist k) η i j) 0
      (overlap i {i, j} ∩ toricAnalyticUnbranchedCoordinates i)) :
    ∀ i, EqOn (η i) 0 (toricAnalyticUnbranchedCoordinates i) := by
  have hRes : ∀ b i, EqOn (r i b) 0 (toricAnalyticBranchOnIntersection b i {i}) := by
    rcases hk.eq_or_lt with hzero | hpos
    · exact hAllowed hzero.symm
    · intro b
      apply hBranchNegativeAnalyticResidueCech_zero b k hpos (fun i => r i b)
      · intro i x hx
        exact ⟨overlap i {i}, r i b, isOpen_puncturedCoordinates _, hx, Subset.rfl, (h i).2.1 b,
          fun _ _ => rfl⟩
      · exact toricAnalyticLogCechZero_residue_closed (twist k) η p r h hClosed b
  have hv (i : MaximalChart) : ∃ v : V → Ω, Differentiable ℂ v ∧
      EqOn (η i) v (toricAnalyticUnbranchedCoordinates i) := by
    obtain ⟨v, hv, hV⟩ := (h i).exists_regular_of_residue_zero (fun b => hRes b i)
    refine ⟨v, differentiableOn_univ.mp ?_, ?_⟩
    · simpa [toricCechPuncturedCoordinates_singleton, puncturedCoordinates] using hv
    · simpa [toricCechPuncturedCoordinates_singleton, puncturedCoordinates] using hV
  choose v hv hV using hv
  have hComp (i j : MaximalChart) :
      EqOn (toricAnalyticTransportCovector (twist k) i j (v j)) (v i) (overlap i {i, j}) := by
    apply continuousOn_eqOn_of_dense_normed (toricAnalyticUnbranchedCoordinates_dense i)
      (isOpen_puncturedCoordinates _)
    · exact (toricAnalyticTransportCovector_differentiableOn (twist k) i j {i, j} (by simp)
        (hv j).differentiableOn).continuousOn
    · exact (hv i).continuous.continuousOn
    · intro x hx
      have hy := toricAnalyticVertexCoordinates_mapsTo_unbranched i j {i, j} (by simp) hx
      have h₁ := hV i hx.2
      have h₂ := hV j hy.2
      have hE := sub_eq_zero.mp (hClosed i j hx)
      change toricAnalyticTransportCovector (twist k) i j (η j) x = η i x at hE
      rw [h₁] at hE
      change _ = v i x
      rw [← hE]
      unfold toricAnalyticTransportCovector
      rw [h₂]
  have hNorm (i j : MaximalChart) :
      EqOn (toricAnalyticNormalizeFrame (twist k) i (fun x => toricAnalyticCovectorLogVector i x (v i x)))
        (toricAnalyticNormalizeFrame (twist k) j (fun x => toricAnalyticCovectorLogVector j x (v j x))) torus := by
    intro z hz
    let x : V := toricMonomialMap (toricVertexChangeExponents 0 i) z
    have hx : x ∈ overlap i {i, j} := fun t _ =>
      toricVertexMonomialChange_ne_zero 0 i (fun s => hz s (Finset.mem_univ _)) t
    have he := toricAnalyticCovectorLogVector_normalize_transport (twist k) i j (v j) z hz
    let m := toricLaurentExponentEquiv.symm (-chartCoordinates i (divisorLocalCharacter (twist k) i))
    have hEq : toricLaurentMonomial x m • toricAnalyticCovectorLogVector i x (v i x) =
        toricLaurentMonomial x m • toricAnalyticCovectorLogVector i x
          (toricAnalyticTransportCovector (twist k) i j (v j) x) := by rw [hComp i j hx]
    exact hEq.trans he
  intro i x hx
  exact (hV i hx).trans (congrFun (toricAnalyticRegularCovectorCechZero_eq_zero k hk v hv hNorm i) x)

end

end Uniruledness.AbelianCover
