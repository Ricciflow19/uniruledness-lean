import Uniruledness.AbelianCover.NormalizationRealBlowupCompactLocal

/-!
# Compactness of the actual resolved normalization cylinder
-/

namespace Uniruledness.AbelianCover

open Function Filter Set Topology TopologicalSpace

noncomputable section

private abbrev Q := NormalizationComplexCylinderOrbit
private abbrev O := ↥normalizationComplexCylinderFreeOrbit
private abbrev X := NormalizationRealCylinderBlowup

/-- Closed orbit subsets contained in the free part have compact
preimage, via the existing open free-orbit chart. -/
theorem normalizationRealBlowupDown_freeCompactPreimage (K : Set Q)
    (hK : IsCompact K) (hSub : K ⊆ normalizationComplexCylinderFreeOrbit) :
    IsCompact (normalizationRealBlowupDown ⁻¹' K) := by
  let T : Set O := Subtype.val ⁻¹' K
  have hT : IsCompact T := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    have h : (Subtype.val : O → Q) '' T = K := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, hSub hx⟩, hx, rfl⟩
    rw [h]
    exact hK
  have hEq : normalizationRealBlowupDown ⁻¹' K = (Sum.inl : O → X) '' T := by
    ext x
    constructor
    · intro hx
      cases x with
      | inl y => exact ⟨y, hx, rfl⟩
      | inr z =>
        have hFree := hSub hx
        exact (hFree ⟨z.proj, rfl⟩).elim
    · rintro ⟨y, hy, rfl⟩
      exact hy
  rw [hEq]
  exact hT.image normalizationRealBlowupFreeInclusion_openEmbedding.continuous

/-- Around every orbit there is a closed neighborhood with compact
preimage in the resolution. -/
theorem normalizationRealBlowupDown_exists_compactPreimage_neighborhood (q : Q) :
    ∃ K ∈ 𝓝 q, IsClosed K ∧ IsCompact (normalizationRealBlowupDown ⁻¹' K) := by
  letI := normalizationComplexCylinderOrbit_compactHausdorff.1
  letI := normalizationComplexCylinderOrbit_compactHausdorff.2
  by_cases hFree : q ∈ normalizationComplexCylinderFreeOrbit
  · obtain ⟨K, hN, hC, hSub⟩ := exists_mem_nhds_isClosed_subset
      (normalizationComplexCylinderFreeOrbit.isOpen.mem_nhds hFree)
    exact ⟨K, hN, hC, normalizationRealBlowupDown_freeCompactPreimage K hC.isCompact hSub⟩
  · have hFix : q ∈ range normalizationRealCylinderFixedOrbit := by
      change ¬ q ∈ (range normalizationRealCylinderFixedOrbit)ᶜ at hFree
      exact not_not.mp hFree
    obtain ⟨p, rfl⟩ := hFix
    obtain ⟨K, hN, hC, hSub⟩ := exists_mem_nhds_isClosed_subset
      ((normalizationRealBlowupOrbitPatch_isOpen p).mem_nhds (normalizationRealBlowupOrbitPatch_mem_fixed p))
    exact ⟨K, hN, hC, normalizationRealBlowupDown_localCompactPreimage p K hC hSub⟩

/-- The resolved cylinder is compact. A finite cover of the original
compact orbit space by closed neighborhoods has compact preimages,
including all exceptional projective fibers. -/
theorem normalizationRealBlowup_compactSpace : CompactSpace X := by
  letI := normalizationComplexCylinderOrbit_compactHausdorff.1
  let K (q : Q) := (normalizationRealBlowupDown_exists_compactPreimage_neighborhood q).choose
  have hK (q : Q) := (normalizationRealBlowupDown_exists_compactPreimage_neighborhood q).choose_spec
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun q : Q => interior (K q)) (fun _ => isOpen_interior)
    (fun q _ => mem_iUnion.mpr ⟨q, mem_interior_iff_mem_nhds.mpr (hK q).1⟩)
  have hCover : (⋃ q ∈ t, normalizationRealBlowupDown ⁻¹' K q) = (univ : Set X) := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨q, hq, hx⟩ := mem_iUnion₂.mp (ht (mem_univ (normalizationRealBlowupDown x)))
    have hMem : normalizationRealBlowupDown x ∈ K q := interior_subset hx
    exact mem_iUnion₂.mpr ⟨q, hq, hMem⟩
  exact ⟨hCover ▸ t.isCompact_biUnion (fun q _ => (hK q).2.2)⟩

/-- The global topology is both compact and Hausdorff. -/
theorem normalizationRealBlowup_compactHausdorff :
    CompactSpace X ∧ T2Space X :=
  ⟨normalizationRealBlowup_compactSpace, normalizationRealBlowup_t2Space⟩

end

end Uniruledness.AbelianCover
