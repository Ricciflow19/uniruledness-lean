import Uniruledness.AbelianCover.MorseBandMarkedNegativeDisk
import Uniruledness.AbelianCover.CompactMorseBandPSC

/-! Preserve a specified negative disk when the remaining Morse
charts only need to exist. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {I M D E : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 13000000 in
/-- The other critical points can use any admissible Morse charts.
The chosen chart retains the entire specified descending disk. -/
theorem exists_compactMorseBand_flow_preserving_one_marked_disk
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    {l l' u' u : ℝ} (hl : l < l') (hu : u' < u)
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hInside : ∀ x, f x ∈ Icc l u → mfderiv (J (I → ℝ)) R f x = 0 → f x ∈ Ioo l' u')
    {d : ℕ} (hDim : Fintype.card I = d + 1)
    (hM : ∀ x, f x ∈ Icc l u → mfderiv (J (I → ℝ)) R f x = 0 → HasPSCMorseChart (I := I) f x d)
    (q : M) (hqBand : f q ∈ Icc l u) (hqCrit : mfderiv (J (I → ℝ)) R f q = 0)
    (c : OpenPartialHomeomorph M (D × E)) (hqC : q ∈ c.source) (h₀ : c q = 0)
    (hc : ContMDiffOn (J (I → ℝ)) (J (D × E)) ∞ c c.source)
    (hci : ContMDiffOn (J (D × E)) (J (I → ℝ)) ∞ c.symm c.target)
    (hQ : ∀ x ∈ c.source, f x = f q + quadraticMorseFunction (c x))
    {r : ℝ} (hr : 0 ≤ r) (hLow : l' < f q - r ^ 2)
    (hSep : ∀ x, f x ∈ Icc l u → mfderiv (J (I → ℝ)) R f x = 0 → x ≠ q →
      f x ∉ Icc (f q - r ^ 2) (f q))
    (hDisk : ∀ z : D, ‖z‖ ≤ r → (z, (0 : E)) ∈ c.target) :
    ∃ A : CompactGradientLikeFlow (D := I → ℝ) f,
      (∀ x, f x ∈ Icc l' u' → mfderiv (J (I → ℝ)) R f x ≠ 0 →
        (0 : ℝ) < mfderiv (J (I → ℝ)) R f x (A.field x)) ∧
      ∀ z : D, ‖z‖ ≤ r →
        (∀ t ≥ 0, A.flow (c.symm (z, 0), t) = c.symm (Real.exp (-t) • z, 0)) ∧
        Tendsto (fun t => A.flow (c.symm (z, 0), t)) atTop (𝓝 q) := by
  classical
  let Z := {x // (f x ∈ Icc l u ∧ mfderiv (J (I → ℝ)) R f x = 0) ∧ x ≠ q}
  have hFin := finite_criticalPointsIn_compactMorseBand f hf hDim hK hM
  let : Finite Z := (hFin.subset (inter_subset_left (t := {x | x ≠ q}))).to_subtype
  choose k j C _ _ _ hCp hC₀ hC hCi hCQ using
    fun x : Z => hM x.val x.property.1.1 x.property.1.2
  let N (i : Option Z) : Type := match i with
    | none => D
    | some z => Euc (k z)
  let V (i : Option Z) : Type := match i with
    | none => E
    | some z => Euc (j z)
  let : ∀ i, NormedAddCommGroup (N i) := fun i => match i with
    | none => inferInstanceAs (NormedAddCommGroup D)
    | some z => inferInstanceAs (NormedAddCommGroup (Euc (k z)))
  let : ∀ i, InnerProductSpace ℝ (N i) := fun i => match i with
    | none => inferInstanceAs (InnerProductSpace ℝ D)
    | some z => inferInstanceAs (InnerProductSpace ℝ (Euc (k z)))
  let : ∀ i, FiniteDimensional ℝ (N i) := fun i => match i with
    | none => inferInstanceAs (FiniteDimensional ℝ D)
    | some z => inferInstanceAs (FiniteDimensional ℝ (Euc (k z)))
  let : ∀ i, NormedAddCommGroup (V i) := fun i => match i with
    | none => inferInstanceAs (NormedAddCommGroup E)
    | some z => inferInstanceAs (NormedAddCommGroup (Euc (j z)))
  let : ∀ i, InnerProductSpace ℝ (V i) := fun i => match i with
    | none => inferInstanceAs (InnerProductSpace ℝ E)
    | some z => inferInstanceAs (InnerProductSpace ℝ (Euc (j z)))
  let : ∀ i, FiniteDimensional ℝ (V i) := fun i => match i with
    | none => inferInstanceAs (FiniteDimensional ℝ E)
    | some z => inferInstanceAs (FiniteDimensional ℝ (Euc (j z)))
  let p (i : Option Z) : M := i.elim q Subtype.val
  let C' (i : Option Z) : OpenPartialHomeomorph M (N i × V i) := match i with
    | none => c
    | some z => C z
  have hp : Injective p := by
    intro i j hi
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some y => exact (y.property.2 hi.symm).elim
    | some x =>
      cases j with
      | none => exact (x.property.2 hi).elim
      | some y => exact congrArg some (Subtype.ext hi)
  have hC' (i : Option Z) : ContMDiffOn (J (I → ℝ)) (J (N i × V i)) ∞ (C' i) (C' i).source := by
    cases i with
    | none => exact hc
    | some z => exact hC z
  have hCi' (i : Option Z) : ContMDiffOn (J (N i × V i)) (J (I → ℝ)) ∞ (C' i).symm (C' i).target := by
    cases i with
    | none => exact hci
    | some z => exact hCi z
  have hCp' (i : Option Z) : p i ∈ (C' i).source := by
    cases i with
    | none => exact hqC
    | some z => exact hCp z
  have hC₀' (i : Option Z) : C' i (p i) = 0 := by
    cases i with
    | none => exact h₀
    | some z => exact hC₀ z
  have hCQ' (i : Option Z) (x : M) (hx : x ∈ (C' i).source) :
      f x = f (p i) + quadraticMorseFunction (C' i x) := by
    cases i with
    | none => exact hQ x hx
    | some z => exact hCQ z x hx
  have hInfo (i : Option Z) : f (p i) ∈ Icc l u ∧ mfderiv (J (I → ℝ)) R f (p i) = 0 := by
    cases i with
    | none => exact ⟨hqBand, hqCrit⟩
    | some z => exact z.property.1
  have hCrit' (x : M) (hx : f x ∈ Icc l u) (hDx : mfderiv (J (I → ℝ)) R f x = 0) : x ∈ range p := by
    by_cases h : x = q
    · exact ⟨none, h.symm⟩
    · exact ⟨some ⟨x, ⟨⟨hx, hDx⟩, h⟩⟩, rfl⟩
  have hSep' (i : Option Z) (hi : i ≠ none) : f (p i) ∉ Icc (f (p none) - r ^ 2) (f (p none)) := by
    cases i with
    | none => exact (hi rfl).elim
    | some z => exact hSep z.val z.property.1.1 z.property.1.2 z.property.2
  obtain ⟨A, hPos, hDisk'⟩ := exists_morseBand_flow_with_marked_negative_disk f hf p hp C'
    hC' hCi' hCp' hC₀' hCQ' hl hu hK (fun i => hInside _ (hInfo i).1 (hInfo i).2)
    hCrit' none hr hLow hSep' hDisk
  exact ⟨A, fun x hx hR => hPos x hx (fun ⟨i, hi⟩ => hR (hi ▸ (hInfo i).2)), hDisk'⟩

end

end Uniruledness.AbelianCover
