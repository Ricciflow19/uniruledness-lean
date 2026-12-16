import Uniruledness.AbelianCover.ProperMorseCriticalValuesOrderedByIndex
import Uniruledness.AbelianCover.PSCMorseHessian
import Uniruledness.AbelianCover.IsolatedMinimumMorseBandPSC

/-! A regular cut separates low- and high-index critical
points in an index-ordered Morse band. Reversing the
height interchanges the two quadratic directions. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := 𝓘(ℝ, ℝ)
private abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin k)

set_option maxHeartbeats 3800000 in
omit [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] in
/-- Between two regular levels of a height ordered by
index, choose a regular level separating the critical
points below a specified index from the others. -/
theorem exists_regular_cut_of_index_ordered_morse_band
    (f : M → ℝ) {a b : ℝ} (hab : a < b)
    (hFin : {x | mfderiv (Model (I → ℝ)) R f x = 0}.Finite)
    (hInj : InjOn f {x | mfderiv (Model (I → ℝ)) R f x = 0})
    (hRa : ∀ x, f x = a → mfderiv (Model (I → ℝ)) R f x ≠ 0)
    (hRb : ∀ x, f x = b → mfderiv (Model (I → ℝ)) R f x ≠ 0)
    (hOrder : ∀ x y, mfderiv (Model (I → ℝ)) R f x = 0 → mfderiv (Model (I → ℝ)) R f y = 0 →
      f x < f y → morseCriticalIndex (I := I) f x ≤ morseCriticalIndex (I := I) f y)
    (k : ℕ) :
    ∃ c ∈ Ioo a b,
      (∀ x, f x = c → mfderiv (Model (I → ℝ)) R f x ≠ 0) ∧
      ∀ x, mfderiv (Model (I → ℝ)) R f x = 0 → f x ∈ Icc a b →
        (f x < c ↔ morseCriticalIndex (I := I) f x < k) ∧
        (c < f x ↔ k ≤ morseCriticalIndex (I := I) f x) := by
  classical
  let C := {x | mfderiv (Model (I → ℝ)) R f x = 0 ∧ f x ∈ Icc a b}
  let C₀ := {x ∈ C | morseCriticalIndex (I := I) f x < k}
  let C₁ := {x ∈ C | k ≤ morseCriticalIndex (I := I) f x}
  let L := insert a (f '' C₀)
  let U := insert b (f '' C₁)
  have hC : C.Finite := hFin.subset (fun _ hx => hx.1)
  have hC₀ : C₀.Finite := hC.subset (fun _ hx => hx.1)
  have hC₁ : C₁.Finite := hC.subset (fun _ hx => hx.1)
  have hL : L.Finite := (hC₀.image f).insert a
  have hU : U.Finite := (hC₁.image f).insert b
  have hLT (v : ℝ) (hv : v ∈ L) (w : ℝ) (hw : w ∈ U) : v < w := by
    rcases mem_insert_iff.mp hv with rfl | ⟨x, hx, rfl⟩
    · rcases mem_insert_iff.mp hw with rfl | ⟨y, hy, rfl⟩
      · exact hab
      · exact lt_of_le_of_ne hy.1.2.1 (fun ha => hRa y ha.symm hy.1.1)
    · rcases mem_insert_iff.mp hw with rfl | ⟨y, hy, rfl⟩
      · exact lt_of_le_of_ne hx.1.2.2 (fun hb => hRb x hb hx.1.1)
      · by_contra! he
        rcases he.eq_or_lt with he | he
        · have hxy := hInj hy.1.1 hx.1.1 he
          exact hx.2.not_ge (hxy ▸ hy.2)
        · exact hx.2.not_ge (hy.2.trans (hOrder y x hy.1.1 hx.1.1 he))
  obtain ⟨l, hl, hMax⟩ := hL.isCompact.exists_isMaxOn ⟨a, mem_insert _ _⟩ continuous_id.continuousOn
  obtain ⟨u, hu, hMin⟩ := hU.isCompact.exists_isMinOn ⟨b, mem_insert _ _⟩ continuous_id.continuousOn
  let c := (l + u) / 2
  have hlu := hLT l hl u hu
  have hlc : l < c := by dsimp [c]; linarith
  have hcu : c < u := by dsimp [c]; linarith
  have hac : a < c := (hMax (mem_insert _ _)).trans_lt hlc
  have hcb : c < b := hcu.trans_le (hMin (mem_insert _ _))
  have hLeft (x : M) (hx : x ∈ C₀) : f x < c :=
    (hMax (mem_insert_of_mem _ (mem_image_of_mem f hx))).trans_lt hlc
  have hRight (x : M) (hx : x ∈ C₁) : c < f x :=
    hcu.trans_le (hMin (mem_insert_of_mem _ (mem_image_of_mem f hx)))
  refine ⟨c, ⟨hac, hcb⟩, ?_, ?_⟩
  · intro x hxc hCrit
    have hx : x ∈ C := ⟨hCrit, hxc.symm ▸ ⟨hac.le, hcb.le⟩⟩
    by_cases h : morseCriticalIndex (I := I) f x < k
    · exact (hLeft x ⟨hx, h⟩).ne hxc
    · exact (hRight x ⟨hx, le_of_not_gt h⟩).ne hxc.symm
  · intro x hCrit hBand
    have hx : x ∈ C := ⟨hCrit, hBand⟩
    exact ⟨⟨fun h => lt_of_not_ge fun hk => h.not_ge (hRight x ⟨hx, hk⟩).le,
      fun h => hLeft x ⟨hx, h⟩⟩,
      ⟨fun h => le_of_not_gt fun hk => h.not_ge (hLeft x ⟨hx, hk⟩).le,
        fun h => hRight x ⟨hx, h⟩⟩⟩

set_option maxHeartbeats 6200000 in
/-- A nondegenerate critical point with at least three
negative directions and at least one positive direction
has an admissible PSC surgery chart for the reversed height. -/
theorem hasPSCMorseChart_neg_of_morseCriticalIndex
    (f : M → ℝ) (hf : ContMDiff (Model (I → ℝ)) R ∞ f) {p : M} {d : ℕ}
    (hDim : Fintype.card I = d + 1)
    (hCrit : mfderiv (Model (I → ℝ)) R f p = 0)
    (hNondegenerate : IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0).det)
    (hLow : 3 ≤ morseCriticalIndex (I := I) f p)
    (hHigh : morseCriticalIndex (I := I) f p < Fintype.card I) :
    HasPSCMorseChart (I := I) (-f) p d := by
  obtain ⟨hQ, c, hp, h₀, hc, hci, hHeight⟩ :=
    exists_manifoldSmoothMorseNormalForm_with_signature f p hf hCrit hNondegenerate
  let Q := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p) 0
  let neg := morseNegativeEigenvalue Q hQ
  let E := EuclideanSpace ℝ {i : I // neg i}
  let V := EuclideanSpace ℝ {i : I // ¬ neg i}
  let k := finrank ℝ V
  let j := finrank ℝ E
  have hJ : j = morseCriticalIndex (I := I) f p := (morseCriticalIndex_eq_finrank f p hQ).symm
  have hRank : k + j = Fintype.card I := by
    change finrank ℝ V + finrank ℝ E = _
    rw [finrank_euclideanSpace, finrank_euclideanSpace, add_comm, ← Fintype.card_sum,
      Fintype.card_congr (Equiv.sumCompl neg)]
  have hk : 0 < k := by omega
  have hj : 3 ≤ j := hJ.symm ▸ hLow
  let L₁ := (stdOrthonormalBasis ℝ V).repr
  let L₂ := (stdOrthonormalBasis ℝ E).repr
  let L : (E × V) ≃L[ℝ] (Euc k × Euc j) :=
    (ContinuousLinearEquiv.prodComm ℝ E V).trans (L₁.toContinuousLinearEquiv.prodCongr L₂.toContinuousLinearEquiv)
  let c' := c.transHomeomorph L.toHomeomorph
  refine ⟨k, j, c', hk, hj, hRank.trans hDim, hp, ?_, ?_, ?_, ?_⟩
  · change L (c p) = 0
    rw [h₀, map_zero]
  · exact L.contDiff.contMDiff.comp_contMDiffOn hc
  · exact hci.comp L.symm.contDiff.contMDiff.contMDiffOn (fun _ hz => hz)
  · intro x hx
    change -f x = -f p + (‖L₂ (c x).1‖ ^ 2 - ‖L₁ (c x).2‖ ^ 2)
    rw [hHeight x hx, L₂.norm_map, L₁.norm_map]
    unfold quadraticMorseFunction
    ring

/-- The spectral index is bounded by the dimension of
the preferred real coordinate space. -/
theorem morseCriticalIndex_le_card (f : M → ℝ) (p : M) :
    morseCriticalIndex (I := I) f p ≤ Fintype.card I := by
  classical
  dsimp only [morseCriticalIndex]
  split
  · rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _
  · exact Nat.zero_le _

set_option maxHeartbeats 6000000 in
/-- A critical point of maximal Morse index becomes an
exact local minimum when the height is reversed. -/
theorem hasMinimumMorseChart_neg_of_maximal_morseCriticalIndex
    (f : M → ℝ) (hf : ContMDiff (Model (I → ℝ)) R ∞ f) {p : M} {d : ℕ}
    (hDim : Fintype.card I = d + 1)
    (hCrit : mfderiv (Model (I → ℝ)) R f p = 0)
    (hNondegenerate : IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0).det)
    (hIndex : morseCriticalIndex (I := I) f p = Fintype.card I) :
    HasMinimumMorseChart (I := I) (-f) p d := by
  obtain ⟨hQ, c, hp, h₀, hc, hci, hHeight⟩ :=
    exists_manifoldSmoothMorseNormalForm_with_signature f p hf hCrit hNondegenerate
  let Q := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p) 0
  let neg := morseNegativeEigenvalue Q hQ
  let E := EuclideanSpace ℝ {i : I // neg i}
  let V := EuclideanSpace ℝ {i : I // ¬ neg i}
  have hE : finrank ℝ E = Fintype.card I := (morseCriticalIndex_eq_finrank f p hQ).symm.trans hIndex
  have hRank : finrank ℝ E + finrank ℝ V = Fintype.card I := by
    rw [finrank_euclideanSpace, finrank_euclideanSpace, ← Fintype.card_sum,
      Fintype.card_congr (Equiv.sumCompl neg)]
  have hV : finrank ℝ V = 0 := by omega
  let : Subsingleton V := Module.finrank_zero_iff.mp hV
  let : Unique V := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  let L : E ≃ₗᵢ[ℝ] Euc (d + 1) := by
    rw [← hE.trans hDim]
    exact (stdOrthonormalBasis ℝ E).repr
  let L₀ : (E × V) ≃L[ℝ] E := LinearEquiv.prodUnique.toContinuousLinearEquiv
  let T := L₀.trans L.toContinuousLinearEquiv
  let c' := c.transHomeomorph T.toHomeomorph
  refine ⟨c', hp, ?_, ?_, ?_, ?_⟩
  · change T (c p) = 0
    rw [h₀, map_zero]
  · exact T.contDiff.contMDiff.comp_contMDiffOn hc
  · exact hci.comp T.symm.contDiff.contMDiff.contMDiffOn (fun _ hz => hz)
  · intro x hx
    change -f x = -f p + ‖L (c x).1‖ ^ 2
    rw [hHeight x hx, L.norm_map]
    unfold quadraticMorseFunction
    rw [show (c x).2 = (0 : V) from Subsingleton.elim _ _, norm_zero]
    ring

end

end Uniruledness.AbelianCover
