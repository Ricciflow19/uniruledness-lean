import Uniruledness.AbelianCover.CompactUnitHeightVectorField

/-! Cut off a gradient-like field outside a compact band while
preserving nonnegative height derivative globally. -/

namespace Uniruledness.AbelianCover

open Bundle Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := Model ℝ

/-- The height differential evaluated on a smooth vector field
is a smooth real-valued function of the base point. -/
theorem contMDiff_heightSlope_of_smooth_field
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f)
    (W : ∀ x : M, TangentSpace (Model E) x)
    (hW : ContMDiff (Model E) ((Model E).prod (Model E)) ∞
      (fun x => TotalSpace.mk' E x (W x))) :
    ContMDiff (Model E) R ∞ (fun x => (mfderiv (Model E) R f x (W x) : ℝ)) :=
  (contMDiff_snd_tangentBundle_modelSpace ℝ R (n := ∞)).comp
    ((hf.contMDiff_tangentMap (by simp : ∞ + 1 ≤ ∞)).comp hW)

/-- The height differential applied to a smooth vector field
is a continuous real-valued function of the base point. -/
theorem continuous_heightSlope_of_smooth_field
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f)
    (W : ∀ x : M, TangentSpace (Model E) x)
    (hW : ContMDiff (Model E) ((Model E).prod (Model E)) ∞
      (fun x => TotalSpace.mk' E x (W x))) :
    Continuous (fun x => (mfderiv (Model E) R f x (W x) : ℝ)) :=
  (contMDiff_heightSlope_of_smooth_field f hf W hW).continuous

/-- Strict positivity of a smooth height slope on a compact set
gives a uniform positive lower bound there. -/
theorem exists_positive_heightSlope_lowerBound_on_compact
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f)
    (W : ∀ x : M, TangentSpace (Model E) x)
    (hW : ContMDiff (Model E) ((Model E).prod (Model E)) ∞
      (fun x => TotalSpace.mk' E x (W x)))
    {K : Set M} (hK : IsCompact K)
    (hPos : ∀ x ∈ K, (0 : ℝ) < mfderiv (Model E) R f x (W x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ mfderiv (Model E) R f x (W x) := by
  let D (x : M) : ℝ := mfderiv (Model E) R f x (W x)
  rcases K.eq_empty_or_nonempty with hEmpty | hNonempty
  · exact ⟨1, zero_lt_one, fun x hx => (show x ∈ (∅ : Set M) from hEmpty ▸ hx).elim⟩
  · obtain ⟨x, hx, hMin⟩ := hK.exists_isMinOn hNonempty
      (continuous_heightSlope_of_smooth_field f hf W hW).continuousOn
    exact ⟨D x, hPos x hx, fun y hy => hMin hy⟩

variable [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E]

/-- A smooth field of nonnegative height slope on a compact
set can be cut off outside that set while retaining the field
on a closed subset of its interior. -/
theorem exists_compact_nonnegative_heightField_matching
    (f : M → ℝ) (W : ∀ x : M, TangentSpace (Model E) x)
    (hW : ContMDiff (Model E) ((Model E).prod (Model E)) ∞
      (fun x => TotalSpace.mk' E x (W x)))
    {K A : Set M} (hA : IsClosed A) (hAK : A ⊆ interior K)
    (hNonneg : ∀ x ∈ K, (0 : ℝ) ≤ mfderiv (Model E) R f x (W x)) :
    ∃ V : ∀ x : M, TangentSpace (Model E) x,
      (∀ x ∉ K, V x = 0) ∧
      ContMDiff (Model E) ((Model E).prod (Model E)) ∞ (fun x => TotalSpace.mk' E x (V x)) ∧
      (∀ x ∈ A, V x = W x) ∧
      ∀ x, (0 : ℝ) ≤ mfderiv (Model E) R f x (V x) := by
  obtain ⟨χ, hχ, hχRange, hχSupp, hχOne⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (I := Model E) (n := ⊤) isOpen_interior hA hAK
  let V (x : M) : TangentSpace (Model E) x := χ x • W x
  have hOff (x : M) (hx : x ∉ K) : V x = 0 := by
    have hχ₀ : χ x = 0 := notMem_support.mp (hχSupp.symm ▸ fun hx' => hx (interior_subset hx'))
    exact show χ x • W x = 0 by rw [hχ₀, zero_smul]
  refine ⟨V, hOff, hχ.smul_section hW, ?_, ?_⟩
  · intro x hx
    change χ x • W x = W x
    rw [(hχOne x).mp hx, one_smul]
  · intro x
    by_cases hx : x ∈ K
    · change (0 : ℝ) ≤ mfderiv (Model E) R f x (χ x • W x)
      rw [map_smul]
      exact mul_nonneg (hχRange (mem_range_self x)).1 (hNonneg x hx)
    · rw [hOff x hx, map_zero]
      exact le_rfl

end

end Uniruledness.AbelianCover
