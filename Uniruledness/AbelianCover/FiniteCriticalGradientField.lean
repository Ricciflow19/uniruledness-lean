import Uniruledness.AbelianCover.RelativeGradientLikeField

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
  obtain ⟨C, W, hC, hOff, hW, hMatch, hZero, hPos⟩ :=
    exists_compactlySupported_gradientLikeField_matching_closed_sets f hf hK hReg
      (fun i => closure (U i)) V (fun _ => isClosed_closure)
      (fun i x hx => interior_subset (hClose i hx).2) hV hClose
      (fun _ ⟨i, hi⟩ => hi ▸ mem_iUnion.mpr ⟨i, subset_closure (hpU i)⟩)
      B (fun i => (hB i).mono (inter_subset_left.trans inter_subset_right))
      (fun i j x hxi hxj => by
        by_cases h : i = j
        · simp [h]
        · exact ((disjoint_left.mp (hDisj i j h)) hxi hxj).elim)
      (fun i x hxi ⟨j, hj⟩ => by
        subst x
        by_cases h : i = j
        · subst j
          exact hB₀ i
        · exact ((disjoint_left.mp (hDisj i j h)) hxi (hpV j)).elim)
      (fun i x hx hxp => hBPos i x hx.1.2 (fun he => hxp ⟨i, he.symm⟩))
  refine ⟨C, W, U, hC, hOff, hW, ?_, fun i => hZero (p i) (mem_range_self i), hPos⟩
  exact fun i => ⟨hU i, hpU i,
    subset_closure.trans ((hClose i).trans (inter_subset_left.trans inter_subset_right)),
    fun x hx => hMatch i x (subset_closure hx)⟩

end

end Uniruledness.AbelianCover
