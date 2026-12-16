import Uniruledness.AbelianCover.CompactUnitHeightVectorField

/-! A single gradient-like field can agree with independently
prescribed smooth models near finitely many critical points. -/

namespace Uniruledness.AbelianCover

open Bundle Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := Model ℝ

set_option maxHeartbeats 4000000 in
/-- If the only critical points in a compact set are a finite
list of interior points, independently prescribed smooth local
gradient-like fields at those points extend to a single smooth
compactly supported gradient-like field. -/
theorem exists_compactlySupported_gradientLikeField_matching_finite
    {ι : Type*} [Finite ι] (p : ι → M) (hp : Injective p)
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f) {K : Set M} (hK : IsCompact K)
    (hInt : ∀ i, p i ∈ interior K)
    (hReg : ∀ x ∈ K \ range p, mfderiv (Model E) R f x ≠ 0)
    (O : ι → Set M) (hO : ∀ i, IsOpen (O i)) (hpO : ∀ i, p i ∈ O i)
    (B : ι → ∀ x : M, TangentSpace (Model E) x)
    (hB : ∀ i, ContMDiffOn (Model E) ((Model E).prod (Model E)) ∞
      (fun x => TotalSpace.mk' E x (B i x)) (O i))
    (hB₀ : ∀ i, B i (p i) = 0)
    (hBPos : ∀ i x, x ∈ O i → x ≠ p i → (0 : ℝ) < mfderiv (Model E) R f x (B i x)) :
    ∃ (C : Set M) (W : ∀ x : M, TangentSpace (Model E) x) (U : ι → Set M),
      IsCompact C ∧ (∀ x ∉ C, W x = 0) ∧
      ContMDiff (Model E) ((Model E).prod (Model E)) ∞ (fun x => TotalSpace.mk' E x (W x)) ∧
      (∀ i, IsOpen (U i) ∧ p i ∈ U i ∧ U i ⊆ O i ∧ ∀ x ∈ U i, W x = B i x) ∧
      (∀ i, W (p i) = 0) ∧
      ∀ x ∈ K \ range p, (0 : ℝ) < mfderiv (Model E) R f x (W x) := by
  classical
  obtain ⟨V₀, hV₀, hDisj₀⟩ := (finite_range p).t2_separation
  let V (i : ι) := V₀ (p i) ∩ O i ∩ interior K
  have hV (i : ι) : IsOpen (V i) :=
    ((hV₀ (p i)).2.inter (hO i)).inter isOpen_interior
  have hpV (i : ι) : p i ∈ V i := ⟨⟨(hV₀ (p i)).1, hpO i⟩, hInt i⟩
  have hDisj (i j : ι) (hij : i ≠ j) : Disjoint (V i) (V j) :=
    (hDisj₀ (mem_range_self i) (mem_range_self j) (hp.ne hij)).mono
      (inter_subset_left.trans inter_subset_left) (inter_subset_left.trans inter_subset_left)
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hSmall (i : ι) : ∃ U : Set M, IsOpen U ∧ p i ∈ U ∧ closure U ⊆ V i := by
    obtain ⟨U, hU, hIncl, hClose, _⟩ := exists_open_between_and_isCompact_closure
      (isCompact_singleton (x := p i)) (hV i) (singleton_subset_iff.mpr (hpV i))
    exact ⟨U, hU, hIncl (mem_singleton _), hClose⟩
  choose U hU hpU hClose using hSmall
  let A := ⋃ i, closure (U i)
  let Z := ⋃ i, V i
  have hAK : A ⊆ K := by
    rintro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact interior_subset (hClose i hi).2
  have hAZ : A ⊆ Z := iUnion_mono hClose
  have hpA (i : ι) : p i ∈ A := mem_iUnion.mpr ⟨i, subset_closure (hpU i)⟩
  let B₀ (x : M) : TangentSpace (Model E) x :=
    if h : ∃ i, x ∈ V i then B (Classical.choose h) x else 0
  have hB₀Eq (i : ι) (x : M) (hx : x ∈ V i) : B₀ x = B i x := by
    have hx' : ∃ j, x ∈ V j := ⟨i, hx⟩
    change (if h : ∃ j, x ∈ V j then B (Classical.choose h) x else 0) = B i x
    rw [dite_eq_left hx']
    have he : Classical.choose hx' = i := by
      by_contra hne
      exact (disjoint_left.mp (hDisj _ _ hne)) (Classical.choose_spec hx') hx
    rw [he]
  have hB₀Smooth : ContMDiffOn (Model E) ((Model E).prod (Model E)) ∞
      (fun x => TotalSpace.mk' E x (B₀ x)) Z := by
    rw [contMDiffOn_iUnion_iff_of_isOpen hV]
    intro i
    exact ((hB i).mono (inter_subset_left.trans inter_subset_right)).congr
      (fun x hx => congrArg (TotalSpace.mk' E x) (hB₀Eq i x hx))
  have hReg' (x : M) (hx : x ∈ K \ A) : mfderiv (Model E) R f x ≠ 0 := by
    apply hReg x ⟨hx.1, ?_⟩
    rintro ⟨i, rfl⟩
    exact hx.2 (hpA i)
  have hPreset (x : M) (hx : x ∈ Z) (hxp : x ∉ range p) :
      (0 : ℝ) < mfderiv (Model E) R f x (B₀ x) := by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    rw [hB₀Eq i x hxi]
    exact hBPos i x hxi.1.2 (fun h => hxp ⟨i, h.symm⟩)
  obtain ⟨C, W, hC, hOff, hW, hSlope, hMatch⟩ :=
    exists_compactlySupported_heightVectorField_matching_convex f hf
      (convex_Ioi (𝕜 := ℝ) (0 : ℝ)) (show (1 : ℝ) ∈ Ioi 0 by norm_num)
      hK (isClosed_iUnion_of_finite (fun _ => isClosed_closure)) hAK
      (isOpen_iUnion hV) hAZ hReg' B₀ hB₀Smooth
      (fun x hx => hPreset x hx.1.1 (fun ⟨i, hi⟩ => hx.2 (hi ▸ hpA i)))
  have hNear (i : ι) (x : M) (hx : x ∈ U i) : W x = B i x := by
    have hx' := subset_closure hx
    exact (hMatch x (mem_iUnion.mpr ⟨i, hx'⟩)).trans (hB₀Eq i x (hClose i hx'))
  refine ⟨C, W, U, hC, hOff, hW, ?_, fun i => (hNear i (p i) (hpU i)).trans (hB₀ i), ?_⟩
  · exact fun i => ⟨hU i, hpU i,
      subset_closure.trans ((hClose i).trans (inter_subset_left.trans inter_subset_right)), hNear i⟩
  · intro x hx
    by_cases hxA : x ∈ A
    · rw [hMatch x hxA]
      exact hPreset x (hAZ hxA) hx.2
    · exact hSlope x ⟨hx.1, hxA⟩

end

end Uniruledness.AbelianCover
