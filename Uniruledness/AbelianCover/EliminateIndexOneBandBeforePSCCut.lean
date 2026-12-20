import Uniruledness.AbelianCover.EliminateFiniteIndexOneBand

/-! The actual consecutive index-two band initializes the iteration
eliminating the lower index-one band. A regular index-two band is
handled by one auxiliary birth. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev K := 𝓘(ℝ, Fin 7 → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)
private abbrev levCoordinates := (EuclideanSpace.equiv (Fin 6) ℝ).symm

variable {M : Type} [TopologicalSpace M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  [ChartedSpace (Fin 7 → ℝ) M] [IsManifold K ∞ M]

omit [T2Space M] [NormalSpace M] [SigmaCompactSpace M] [IsManifold K ∞ M] in
/-- Reindex the exact family between the two original marked atlases. -/
theorem HasExactFramedCircleFamilyBetweenMarks.reindex
    {ι ι' : Type} [Finite ι] [Finite ι']
    {f g : M → ℝ} {a c : ℝ}
    {A : RegularLevelAtlas (I := Fin 7) f a 6} {B : RegularLevelAtlas (I := Fin 7) g c 6}
    (E : ι' ≃ ι) (h : HasExactFramedCircleFamilyBetweenMarks (ι := ι) f g a c A B) :
    HasExactFramedCircleFamilyBetweenMarks (ι := ι') f g a c A B := by
  let := A.chartedSpace
  let := B.chartedSpace
  let := realLinearChartedSpace (M := {x // f x = a}) levCoordinates
  let := realLinearChartedSpace (M := {x // g x = c}) levCoordinates
  obtain ⟨T, r, s, hr, hrs, hRad, hDisj, ρ, hρ, hR, hBelow, hOff, ⟨S⟩⟩ := h
  obtain ⟨S', _, _⟩ := S.exists_reindex E
  exact ⟨fun i => T (E i), r, s, hr, hrs, fun i => hRad (E i),
    (fun i j hij => hDisj (fun he => hij (E.injective he))), fun i => ρ (E i),
    fun i => hρ (E i), fun i => hR (E i), fun i => hBelow (E i), fun i => hOff (E i), ⟨S'⟩⟩

set_option maxHeartbeats 13000000 in
set_option synthInstance.maxHeartbeats 750000 in
/-- At a regular PSC level following the index-one and index-two
bands of a finite proper Morse height, the lower mark is the source
of an exact family of index-two surgeries leading to a simply
connected PSC marked level. If the original index-two band is
nonempty, its actual number of critical points is preserved.
Otherwise a single auxiliary index-two surgery initializes the family. -/
theorem exists_eliminated_indexOne_band_before_psc_cut
    (hOrient : PositiveJacobianAtlas K M) (q₀ : sphere (0 : Euc 5) 1)
    (f : M → ℝ) (hf : FiniteProperMorseHeight f) {a t c : ℝ} (hat : a ≤ t) (htc : t < c)
    (hRegA : ∀ x, f x = a → mfderiv K R f x ≠ 0)
    (hRegT : ∀ x, f x = t → mfderiv K R f x ≠ 0)
    (hRegC : ∀ x, f x = c → mfderiv K R f x ≠ 0)
    (hIndexOne : ∀ x, f x ∈ Icc a t → mfderiv K R f x = 0 →
      morseCriticalIndex (I := Fin 7) f x = 1)
    (hIndexTwo : ∀ x, f x ∈ Icc t c → mfderiv K R f x = 0 →
      morseCriticalIndex (I := Fin 7) f x = 2)
    (hPath : ∀ s ∈ Ioc a t, (∀ x, f x = s → mfderiv K R f x ≠ 0) →
      PathConnectedSpace {x // f x = s})
    (hSC : SimplyConnectedSpace {x // f x = c})
    (A : RegularLevelAtlas (I := Fin 7) f a 6)
    (D : RegularLevelAtlas (I := Fin 7) (-f) (-c) 6) (hPSC : D.HasPositiveScalarCurvature) :
    ∃ (g : M → ℝ) (c' : ℝ) (B : RegularLevelAtlas (I := Fin 7) g c' 6) (k : ℕ),
      FiniteProperMorseHeight g ∧ (∀ x, g x = c' → mfderiv K R g x ≠ 0) ∧
      B.HasPositiveScalarCurvature ∧ SimplyConnectedSpace {x // g x = c'} ∧
      HasExactFramedCircleFamilyBetweenMarks (ι := Fin (k + 1)) f g a c' A B ∧
      ((k = 0 ∧ ∀ x, f x ∈ Icc t c → mfderiv K R f x ≠ 0) ∨
        ∃ p : Fin (k + 1) → M, Injective p ∧
          range p = {x | f x ∈ Icc t c ∧ mfderiv K R f x = 0}) := by
  classical
  obtain ⟨A_t⟩ := exists_regularLevelAtlas f t 6 (Fintype.card_fin 7) hf.smooth hRegT
  obtain ⟨A_c⟩ := exists_regularLevelAtlas f c 6 (Fintype.card_fin 7) hf.smooth hRegC
  have hPC : A_c.HasPositiveScalarCurvature :=
    D.psc_of_same_level A_c (fun z => by change -f z = -c ↔ f z = c; rw [neg_inj]) hPSC
  have hBand := exists_marked_index_two_band_description f hf.smooth hf.compactBand hf.finiteCrit
    hf.distinctCrit hf.morse (Fintype.card_fin 7) htc hRegT hRegC hIndexTwo A_t A_c
  rcases hBand with ⟨hNo, _⟩ | ⟨k, p, hp, hRange, hFamily⟩
  · obtain ⟨v, d, E, hv, hRegD, hPE, hSCE, hAux⟩ :=
      exists_auxiliary_psc_circle_surgery_from_mark q₀ f hf hRegC A_c hPC hSC
    have hAux' := hAux.precompose_regular_band hf htc.le hNo A_t
    let : TopologicalSpace Unit := ⊥
    let : DiscreteTopology Unit := ⟨rfl⟩
    obtain ⟨g, c', B, hg, hRc', hPB, hSC', hF⟩ :=
      exists_eliminated_finite_indexOne_band hOrient q₀ f hf hat hRegA hRegT hIndexOne hPath
        A A_t v hv hRegD E hPE hSCE hAux'
    let F : Fin 1 ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _ }
    exact ⟨g, c', B, 0, hg, hRc', hPB, hSC', hF.reindex F, Or.inl ⟨rfl, hNo⟩⟩
  · let : TopologicalSpace (Fin (k + 1)) := ⊥
    let : DiscreteTopology (Fin (k + 1)) := ⟨rfl⟩
    obtain ⟨g, c', B, hg, hRc', hPB, hSC', hF⟩ :=
      exists_eliminated_finite_indexOne_band hOrient q₀ f hf hat hRegA hRegT hIndexOne hPath
        A A_t f hf hRegC A_c hPC hSC hFamily.to_exact
    exact ⟨g, c', B, k, hg, hRc', hPB, hSC', hF, Or.inr ⟨p, hp, hRange⟩⟩

end

end Uniruledness.AbelianCover
