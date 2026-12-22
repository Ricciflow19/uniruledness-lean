import Uniruledness.AbelianCover.CompactMorseBandPSC
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph

/-! A quadratic Morse chart transfers through an identified open piece. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {I K M P : Type} [Fintype I] [Fintype K]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [TopologicalSpace P] [ChartedSpace (K → ℝ) P]

set_option maxHeartbeats 8500000 in
/-- The original quadratic chart, composed with the inverse chart of an
open piece, gives the same quadratic expression and signature. -/
theorem exists_quadraticMorseChart_of_openPiece
    {D E : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : M → ℝ} {F : P → ℝ} (U : Opens M) (p : U) (i : U → P)
    (hi : IsLocalDiffeomorph (J (I → ℝ)) (J (K → ℝ)) ∞ i) {c : ℝ}
    (hEq : ∀ x, F (i x) = c + f x.val)
    (e : OpenPartialHomeomorph M (D × E)) (hp : p.val ∈ e.source) (h₀ : e p.val = 0)
    (he : ContMDiffOn (J (I → ℝ)) (J (D × E)) ∞ e e.source)
    (hei : ContMDiffOn (J (D × E)) (J (I → ℝ)) ∞ e.symm e.target)
    (hQ : ∀ x ∈ e.source, f x = f p.val + quadraticMorseFunction (e x)) :
    ∃ T : OpenPartialHomeomorph P (D × E),
      i p ∈ T.source ∧ T (i p) = 0 ∧
      ContMDiffOn (J (K → ℝ)) (J (D × E)) ∞ T T.source ∧
      ContMDiffOn (J (D × E)) (J (K → ℝ)) ∞ T.symm T.target ∧
      ∀ z ∈ T.source, F z = F (i p) + quadraticMorseFunction (T z) := by
  obtain ⟨A, hA, hAi⟩ := hi p
  let B := opensInclusion_partialDiffeomorph (I := J (I → ℝ)) U ⟨p⟩
  let C : PartialDiffeomorph (J (I → ℝ)) (J (D × E)) M (D × E) ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := he
      contMDiffOn_invFun := hei }
  let T := (A.symm.trans B).trans C
  have hAp : A p = i p := (hAi hA).symm
  have hApT : i p ∈ A.target := hAp ▸ A.map_source hA
  have hApInv : A.symm (i p) = p := hAp ▸ A.left_inv hA
  have hTp : i p ∈ T.source := by
    change (i p ∈ A.target ∧ A.symm (i p) ∈ (univ : Set U)) ∧ (A.symm (i p)).val ∈ e.source
    exact ⟨⟨hApT, mem_univ _⟩, hApInv.symm ▸ hp⟩
  refine ⟨T.toOpenPartialHomeomorph, hTp, ?_, T.contMDiffOn_toFun, T.contMDiffOn_invFun, ?_⟩
  · change e (A.symm (i p)).val = 0
    rw [hApInv, h₀]
  · intro z hz
    change (z ∈ A.target ∧ A.symm z ∈ (univ : Set U)) ∧ (A.symm z).val ∈ e.source at hz
    have hZ : i (A.symm z) = z := (hAi (A.map_target hz.1.1)).trans (A.right_inv hz.1.1)
    change F z = F (i p) + quadraticMorseFunction (e (A.symm z).val)
    calc
      F z = c + f (A.symm z).val := (congrArg F hZ).symm.trans (hEq (A.symm z))
      _ = F (i p) + quadraticMorseFunction (e (A.symm z).val) := by
        rw [hQ _ hz.2, hEq p, add_assoc]

/-- Admissible Morse charts persist under a smooth open piece identification,
including when its height is translated by a constant. -/
theorem HasPSCMorseChart.of_openPiece
    {f : M → ℝ} {F : P → ℝ} {d : ℕ} (U : Opens M) (p : U) (i : U → P)
    (hi : IsLocalDiffeomorph (J (I → ℝ)) (J (K → ℝ)) ∞ i) {c : ℝ}
    (hEq : ∀ x, F (i x) = c + f x.val)
    (h : HasPSCMorseChart (I := I) f p.val d) : HasPSCMorseChart (I := K) F (i p) d := by
  obtain ⟨k, j, e, hk, hj, hDim, hp, h₀, he, hei, hQ⟩ := h
  obtain ⟨T, hpT, hT₀, hT, hTi, hTQ⟩ :=
    exists_quadraticMorseChart_of_openPiece U p i hi hEq e hp h₀ he hei hQ
  exact ⟨k, j, T, hk, hj, hDim, hpT, hT₀, hT, hTi, hTQ⟩

end

end Uniruledness.AbelianCover
