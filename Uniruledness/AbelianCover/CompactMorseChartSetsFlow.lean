import Uniruledness.AbelianCover.RelativeGradientLikeField
import Uniruledness.AbelianCover.FiniteMorseFlowConnectionElimination
import Uniruledness.AbelianCover.CompactNondecreasingHeightField
import Uniruledness.AbelianCover.MorseGradientChartFlowCompatibility

/-! A Morse flow can agree with quadratic models on prescribed
compact pieces of their charts, including full stable disks. -/

namespace Uniruledness.AbelianCover

open Bundle Function Set Topology
open scoped ContDiff Manifold

noncomputable section

/-- Finitely many pairwise disjoint compact sets have pairwise disjoint open neighborhoods. -/
theorem exists_disjoint_open_neighborhoods_of_finite_compacts
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [Finite ι]
    (B : ι → Set M) (hB : ∀ i, IsCompact (B i)) (hDisj : Pairwise (Disjoint on B)) :
    ∃ O : ι → Set M, (∀ i, IsOpen (O i) ∧ B i ⊆ O i) ∧ Pairwise (Disjoint on O) := by
  classical
  have hSep (i : ι) : SeparatedNhds (B i) (⋃ j : {j // j ≠ i}, B j.val) := by
    have hOther : IsCompact (⋃ j : {j // j ≠ i}, B j.val) :=
      isCompact_iUnion (fun j : {j // j ≠ i} => hB j.val)
    apply SeparatedNhds.of_isCompact_isCompact (hB i) hOther
    refine disjoint_iUnion_right.mpr fun j => hDisj (Ne.symm j.property)
  choose U V hU hV hBU hBV hUV using hSep
  let O (i : ι) := U i ∩ ⋂ j : {j // j ≠ i}, V j.val
  have hOpen (i : ι) : IsOpen (O i) := (hU i).inter (isOpen_iInter_of_finite fun j => hV j.val)
  have hSub (i : ι) : B i ⊆ O i := by
    intro x hx
    exact ⟨hBU i hx, mem_iInter.mpr fun j => hBV j.val (mem_iUnion.mpr ⟨⟨i, Ne.symm j.property⟩, hx⟩)⟩
  refine ⟨O, fun i => ⟨hOpen i, hSub i⟩, ?_⟩
  intro i j hij
  exact (hUV i).mono inter_subset_left (inter_subset_right.trans (iInter_subset _ ⟨i, hij⟩))

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

variable {F M ι : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold (J F) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [Finite ι]
  {D E : ι → Type}
  [∀ i, NormedAddCommGroup (D i)] [∀ i, InnerProductSpace ℝ (D i)] [∀ i, FiniteDimensional ℝ (D i)]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

set_option maxHeartbeats 8850000 in
/-- The flow can be prescribed on neighborhoods of pairwise disjoint compact
subsets of the critical charts, with positive height derivative at all
regular points of the interior band. -/
theorem exists_compactMorseBand_flow_matching_compactChartSets
    (f : M → ℝ) (hf : ContMDiff (J F) R ∞ f)
    (p : ι → M)
    (c : ∀ i, OpenPartialHomeomorph M (D i × E i))
    (hc : ∀ i, ContMDiffOn (J F) (J (D i × E i)) ∞ (c i) (c i).source)
    (hci : ∀ i, ContMDiffOn (J (D i × E i)) (J F) ∞ (c i).symm (c i).target)
    (h₀ : ∀ i, c i (p i) = 0)
    (hQ : ∀ i x, x ∈ (c i).source → f x = f (p i) + quadraticMorseFunction (c i x))
    {l l' u' u : ℝ} (hl : l < l') (hu : u' < u)
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hCrit : ∀ x, f x ∈ Icc l u → mfderiv (J F) R f x = 0 → x ∈ range p)
    (B : ι → Set M) (hB : ∀ i, IsCompact (B i))
    (hpB : ∀ i, p i ∈ B i)
    (hBU : ∀ i, B i ⊆ (c i).source ∩ f ⁻¹' Ioo l' u')
    (hDisj : Pairwise (Disjoint on B)) :
    ∃ (A : CompactGradientLikeFlow (D := F) f) (U : ι → Set M),
      (∀ i, IsOpen (U i) ∧ B i ⊆ U i ∧ U i ⊆ (c i).source ∧
        ∀ x ∈ U i, A.field x = morseChartGradientField (c i) x) ∧
      (∀ i, A.field (p i) = 0) ∧
      (∀ x, f x ∈ Icc l' u' → x ∉ range p → (0 : ℝ) < mfderiv (J F) R f x (A.field x)) ∧
      ∀ i (z : D i × E i) {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
        (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ (c i).target ∧
          (c i).symm (quadraticMorseGradientFlow t z) ∈ U i) →
        ∀ t ∈ Ioo a b, A.flow ((c i).symm z, t) = (c i).symm (quadraticMorseGradientFlow t z) := by
  classical
  let K := f ⁻¹' Icc l u
  let L := f ⁻¹' Icc l' u'
  let O' := f ⁻¹' Ioo l' u'
  have hO' : IsOpen O' := isOpen_Ioo.preimage hf.continuous
  have hO'L : O' ⊆ L := preimage_mono Ioo_subset_Icc_self
  have hL : IsClosed L := isClosed_Icc.preimage hf.continuous
  have hLK : L ⊆ interior K := fun x hx =>
    interior_maximal (preimage_mono Ioo_subset_Icc_self) (isOpen_Ioo.preimage hf.continuous)
      (show f x ∈ Ioo l u from ⟨hl.trans_le hx.1, hx.2.trans_lt hu⟩)
  have hReg (x : M) (hx : x ∈ K \ range p) : mfderiv (J F) R f x ≠ 0 := fun h => hx.2 (hCrit x hx.1 h)
  obtain ⟨V, hV, hVD⟩ := exists_disjoint_open_neighborhoods_of_finite_compacts B hB hDisj
  let O (i : ι) := V i ∩ ((c i).source ∩ O')
  have hO (i : ι) : IsOpen (O i) := (hV i).1.inter ((c i).open_source.inter hO')
  have hBO (i : ι) : B i ⊆ O i := fun x hx => ⟨(hV i).2 hx, hBU i hx⟩
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace F M
  choose U hU hUIncl hUClose _ using fun i => exists_open_between_and_isCompact_closure (hB i) (hO i) (hBO i)
  let Z (i : ι) (x : M) : TangentSpace (J F) x := morseChartGradientField (c i) x
  have hZ (i : ι) : ContMDiffOn (J F) ((J F).prod (J F)) ∞ (fun x => TotalSpace.mk' F x (Z i x)) (O i) :=
    (contMDiffOn_morseChartGradientField (c i) (hc i) (hci i)).mono (inter_subset_right.trans inter_subset_left)
  have hZ₀ (i : ι) : Z i (p i) = 0 := morseChartGradientField_eq_zero_at_center (F := F) (c i) (h₀ i)
  have hZPos (i : ι) (x : M) (hx : x ∈ O i) (hne : x ∉ range p) :
      (0 : ℝ) < mfderiv (J F) R f x (Z i x) :=
    mfderiv_morseChartGradientField_pos hf (c i) (hci i) (hBU i (hpB i)).1 (h₀ i)
      (hQ i) hx.2.1 (fun h => hne ⟨i, h.symm⟩)
  obtain ⟨_, W₀, _, _, hW₀, hMatch₀, hZero₀, hPos₀⟩ :=
    exists_compactlySupported_gradientLikeField_matching_closed_sets f hf hK hReg
      (fun i => closure (U i)) O (fun _ => isClosed_closure)
      (fun i x hx => interior_subset (hLK (hO'L (hUClose i hx).2.2))) hO hUClose
      (fun _ ⟨i, hi⟩ => hi ▸ mem_iUnion.mpr ⟨i, subset_closure (hUIncl i (hpB i))⟩)
      Z hZ
      (fun i j x hx hy => by
        by_cases h : i = j
        · simp [h]
        · exact ((disjoint_left.mp (hVD h)) hx.1 hy.1).elim)
      (fun i x hx ⟨j, hj⟩ => by
        subst x
        by_cases h : i = j
        · subst j
          exact hZ₀ i
        · exact ((disjoint_left.mp (hVD h)) hx.1 (hBO j (hpB j)).1).elim)
      hZPos
  have hSlope (x : M) (hx : x ∈ K) : (0 : ℝ) ≤ mfderiv (J F) R f x (W₀ x) := by
    by_cases h : x ∈ range p
    · rw [hZero₀ x h, map_zero]
      exact le_rfl
    · exact (hPos₀ x ⟨hx, h⟩).le
  obtain ⟨W, hOff, hW, hMatch, hNonneg⟩ :=
    exists_compact_nonnegative_heightField_matching f W₀ hW₀ hL hLK hSlope
  obtain ⟨Φ, hΦ, hZero, hFlow, hAdd⟩ := exists_smooth_manifoldFlow_of_compact_support W hW hK hOff
  let A : CompactGradientLikeFlow (D := F) f :=
    ⟨W, Φ, K, hK, hOff, hW, hΦ, hZero, hFlow, hAdd, hNonneg⟩
  have hNear (i : ι) (x : M) (hx : x ∈ U i) : W x = Z i x :=
    (hMatch x (hO'L (hUClose i (subset_closure hx)).2.2)).trans (hMatch₀ i x (subset_closure hx))
  refine ⟨A, U, ?_, fun i => (hNear i _ (hUIncl i (hpB i))).trans (hZ₀ i), ?_, ?_⟩
  · exact fun i => ⟨hU i, hUIncl i, fun _ hx => (hUClose i (subset_closure hx)).2.1, hNear i⟩
  · intro x hx hne
    change (0 : ℝ) < mfderiv (J F) R f x (W x)
    rw [hMatch x hx]
    exact hPos₀ x ⟨interior_subset (hLK hx), hne⟩
  · intro i z a b hStart hDomain
    exact morseGradientFlow_eq_quadratic_in_chart_interval (c i) (hci i) W hW Φ hZero hFlow
      (hNear i) z hStart hDomain

end

end Uniruledness.AbelianCover
