import Uniruledness.AbelianCover.CompactUnitHeightVectorField

/-! Extend compatible gradient-like fields while preserving
their values on prescribed closed subsets. -/

namespace Uniruledness.AbelianCover

open Bundle Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

set_option maxHeartbeats 5000000 in
/-- A finite family of compatible local gradient-like fields can be
preserved on closed subsets of a compact region. The prescribed subsets
may contain regular trajectories as well as the critical points. -/
theorem exists_compactlySupported_gradientLikeField_matching_closed_sets
    {ι : Type*} [Finite ι]
    (f : M → ℝ) (hf : ContMDiff (J E) R ∞ f) {K C : Set M} (hK : IsCompact K)
    (hReg : ∀ x ∈ K \ C, mfderiv (J E) R f x ≠ 0)
    (A O : ι → Set M) (hA : ∀ i, IsClosed (A i)) (hAK : ∀ i, A i ⊆ K)
    (hO : ∀ i, IsOpen (O i)) (hAO : ∀ i, A i ⊆ O i) (hCrit : C ⊆ ⋃ i, A i)
    (B : ι → ∀ x : M, TangentSpace (J E) x)
    (hB : ∀ i, ContMDiffOn (J E) ((J E).prod (J E)) ∞
      (fun x => TotalSpace.mk' E x (B i x)) (O i))
    (hAgree : ∀ i j x, x ∈ O i → x ∈ O j → B i x = B j x)
    (hZero : ∀ i x, x ∈ O i → x ∈ C → B i x = 0)
    (hPos : ∀ i x, x ∈ O i → x ∉ C → (0 : ℝ) < mfderiv (J E) R f x (B i x)) :
    ∃ (S : Set M) (W : ∀ x : M, TangentSpace (J E) x),
      IsCompact S ∧ (∀ x ∉ S, W x = 0) ∧
      ContMDiff (J E) ((J E).prod (J E)) ∞ (fun x => TotalSpace.mk' E x (W x)) ∧
      (∀ i x, x ∈ A i → W x = B i x) ∧
      (∀ x ∈ C, W x = 0) ∧
      ∀ x ∈ K \ C, (0 : ℝ) < mfderiv (J E) R f x (W x) := by
  classical
  let A₀ := ⋃ i, A i
  let O₀ := ⋃ i, O i
  have hA₀ : A₀ ⊆ K := iUnion_subset hAK
  have hA₀O : A₀ ⊆ O₀ := iUnion_mono hAO
  let B₀ (x : M) : TangentSpace (J E) x :=
    if hx : ∃ i, x ∈ O i then B (Classical.choose hx) x else 0
  have hB₀Eq (i : ι) (x : M) (hx : x ∈ O i) : B₀ x = B i x := by
    have hx' : ∃ j, x ∈ O j := ⟨i, hx⟩
    change (if h : ∃ j, x ∈ O j then B (Classical.choose h) x else 0) = B i x
    rw [dite_eq_left hx']
    exact hAgree _ i x (Classical.choose_spec hx') hx
  have hB₀ : ContMDiffOn (J E) ((J E).prod (J E)) ∞ (fun x => TotalSpace.mk' E x (B₀ x)) O₀ := by
    rw [contMDiffOn_iUnion_iff_of_isOpen hO]
    exact fun i => (hB i).congr (fun x hx => congrArg (TotalSpace.mk' E x) (hB₀Eq i x hx))
  have hPos₀ (x : M) (hx : x ∈ O₀) (hxC : x ∉ C) : (0 : ℝ) < mfderiv (J E) R f x (B₀ x) := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [hB₀Eq i x hi]
    exact hPos i x hi hxC
  obtain ⟨S, W, hS, hOff, hW, hSlope, hMatch⟩ :=
    exists_compactlySupported_heightVectorField_matching_convex f hf (convex_Ioi (𝕜 := ℝ) (0 : ℝ))
      (show (1 : ℝ) ∈ Ioi 0 by norm_num) hK (isClosed_iUnion_of_finite hA) hA₀
      (isOpen_iUnion hO) hA₀O (fun x hx => hReg x ⟨hx.1, fun h => hx.2 (hCrit h)⟩)
      B₀ hB₀ (fun x hx => hPos₀ x hx.1.1 (fun h => hx.2 (hCrit h)))
  have hMatch' (i : ι) (x : M) (hx : x ∈ A i) : W x = B i x :=
    (hMatch x (mem_iUnion.mpr ⟨i, hx⟩)).trans (hB₀Eq i x (hAO i hx))
  refine ⟨S, W, hS, hOff, hW, hMatch', ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCrit hx)
    exact (hMatch' i x hi).trans (hZero i x (hAO i hi) hx)
  · intro x hx
    by_cases hxA : x ∈ A₀
    · rw [hMatch x hxA]
      exact hPos₀ x (hA₀O hxA) hx.2
    · exact hSlope x ⟨hx.1, hxA⟩

end

end Uniruledness.AbelianCover
