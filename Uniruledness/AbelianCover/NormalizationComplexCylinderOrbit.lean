import Uniruledness.AbelianCover.NormalizationRealFixedLocus
import Uniruledness.AbelianCover.InvolutionQuotientTopology

/-!
# The actual compact normalization cylinder and reflection quotient
-/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev F := normalizationRealPoints

local instance normalizationCylinderToricT2 : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) :=
  complexProjectivization_t2Space ToricHomogeneousIndex
local instance normalizationCylinderBranchT2 : T2Space (ℙ ℂ (Fin 4 → ℂ)) :=
  complexProjectivization_t2Space (Fin 4)

/-- The actual compact cylinder over the complex normalization. -/
abbrev NormalizationComplexCylinder := Z × Icc (-1 : ℝ) 1

/-- Complex conjugation combined with time reversal. -/
def normalizationComplexCylinderReflection (p : NormalizationComplexCylinder) :
    NormalizationComplexCylinder :=
  (normalizationComplexConjugation p.1, ⟨-p.2.val, ⟨by linarith [p.2.property.2], by linarith [p.2.property.1]⟩⟩)

theorem normalizationComplexCylinderReflection_involutive :
    Involutive normalizationComplexCylinderReflection := by
  intro p
  exact Prod.ext (normalizationComplexConjugation_involutive p.1) (Subtype.ext (neg_neg p.2.val))

theorem normalizationComplexCylinderReflection_continuous :
    Continuous normalizationComplexCylinderReflection :=
  (normalizationComplexConjugation_continuous.comp continuous_fst).prodMk
    ((continuous_subtype_val.comp continuous_snd).neg.subtype_mk _)

theorem normalizationComplexCylinder_compactSpace : CompactSpace NormalizationComplexCylinder := by
  letI : CompactSpace (Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  infer_instance

abbrev NormalizationComplexCylinderOrbit :=
  InvolutionOrbitSpace normalizationComplexCylinderReflection normalizationComplexCylinderReflection_involutive

def normalizationComplexCylinderOrbitProjection : NormalizationComplexCylinder → NormalizationComplexCylinderOrbit :=
  involutionOrbitMap normalizationComplexCylinderReflection normalizationComplexCylinderReflection_involutive

theorem normalizationComplexCylinderOrbit_compactHausdorff :
    CompactSpace NormalizationComplexCylinderOrbit ∧ T2Space NormalizationComplexCylinderOrbit := by
  letI := normalizationComplexCylinder_compactSpace
  exact ⟨involutionOrbitSpace_compactSpace normalizationComplexCylinderReflection
    normalizationComplexCylinderReflection_involutive,
    involutionOrbitSpace_t2Space normalizationComplexCylinderReflection
      normalizationComplexCylinderReflection_involutive normalizationComplexCylinderReflection_continuous⟩

theorem normalizationComplexCylinderOrbitProjection_continuous :
    Continuous normalizationComplexCylinderOrbitProjection :=
  involutionOrbitMap_continuous _ _

theorem normalizationComplexCylinderOrbitProjection_isOpenMap :
    IsOpenMap normalizationComplexCylinderOrbitProjection :=
  involutionOrbitMap_isOpenMap _ _ normalizationComplexCylinderReflection_continuous

theorem normalizationComplexCylinderOrbitProjection_surjective :
    Surjective normalizationComplexCylinderOrbitProjection :=
  involutionOrbitMap_surjective _ _

theorem normalizationComplexCylinderReflection_fixed_iff (p : NormalizationComplexCylinder) :
    normalizationComplexCylinderReflection p = p ↔ p.2.val = 0 ∧ p.1 ∈ normalizationRealPoints := by
  constructor
  · intro h
    have hT : -p.2.val = p.2.val := congrArg (fun x : NormalizationComplexCylinder => x.2.val) h
    exact ⟨by linarith, congrArg Prod.fst h⟩
  · rintro ⟨hT, hF⟩
    apply Prod.ext (show normalizationComplexConjugation p.1 = p.1 from hF)
    apply Subtype.ext
    change -p.2.val = p.2.val
    rw [hT, neg_zero]

/-- The fixed locus in the cylinder is the original real manifold
at the central time. -/
def normalizationRealCylinderFixedInclusion (x : F) : NormalizationComplexCylinder :=
  (x.val, ⟨0, by norm_num⟩)

theorem normalizationRealCylinderFixedInclusion_continuous :
    Continuous normalizationRealCylinderFixedInclusion :=
  continuous_subtype_val.prodMk continuous_const

theorem normalizationRealCylinderFixedInclusion_range :
    range normalizationRealCylinderFixedInclusion =
      {x | normalizationComplexCylinderReflection x = x} := by
  ext x
  rw [mem_range, mem_setOf_eq, normalizationComplexCylinderReflection_fixed_iff]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨rfl, p.property⟩
  · rintro ⟨ht, hF⟩
    exact ⟨⟨x.1, hF⟩, Prod.ext rfl (Subtype.ext ht.symm)⟩

def normalizationRealCylinderFixedOrbit (p : F) : NormalizationComplexCylinderOrbit :=
  normalizationComplexCylinderOrbitProjection (normalizationRealCylinderFixedInclusion p)

theorem normalizationRealCylinderFixedOrbit_continuous :
    Continuous normalizationRealCylinderFixedOrbit :=
  normalizationComplexCylinderOrbitProjection_continuous.comp normalizationRealCylinderFixedInclusion_continuous

theorem normalizationRealCylinderFixedOrbit_injective :
    Injective normalizationRealCylinderFixedOrbit := by
  intro p q h
  have h' := (involutionOrbitMap_eq_iff normalizationComplexCylinderReflection
    normalizationComplexCylinderReflection_involutive (normalizationRealCylinderFixedInclusion p)
    (normalizationRealCylinderFixedInclusion q)).mp h
  have hFix : normalizationComplexCylinderReflection (normalizationRealCylinderFixedInclusion p) =
      normalizationRealCylinderFixedInclusion p :=
    (normalizationComplexCylinderReflection_fixed_iff _).mpr ⟨rfl, p.property⟩
  rw [hFix, or_self] at h'
  exact Subtype.ext (congrArg Prod.fst h').symm

theorem normalizationRealCylinderFixedOrbit_isClosed_range :
    IsClosed (range normalizationRealCylinderFixedOrbit) := by
  letI := normalizationComplexCylinderOrbit_compactHausdorff.2
  exact (isCompact_range normalizationRealCylinderFixedOrbit_continuous).isClosed

theorem normalizationComplexCylinderOrbitProjection_mem_fixed_iff (p : NormalizationComplexCylinder) :
    normalizationComplexCylinderOrbitProjection p ∈ range normalizationRealCylinderFixedOrbit ↔
      normalizationComplexCylinderReflection p = p := by
  constructor
  · rintro ⟨x, hx⟩
    have hFix := (normalizationComplexCylinderReflection_fixed_iff
      (normalizationRealCylinderFixedInclusion x)).mpr ⟨rfl, x.property⟩
    have hEq := (involutionOrbitMap_eq_iff normalizationComplexCylinderReflection
      normalizationComplexCylinderReflection_involutive (normalizationRealCylinderFixedInclusion x) p).mp hx
    rw [hFix, or_self] at hEq
    rw [hEq]
    exact hFix
  · intro h
    have hMem : p ∈ {x | normalizationComplexCylinderReflection x = x} := h
    rw [← normalizationRealCylinderFixedInclusion_range] at hMem
    obtain ⟨x, hx⟩ := hMem
    exact ⟨x, congrArg normalizationComplexCylinderOrbitProjection hx⟩

/-- The open free part of the cylinder orbit space. -/
def normalizationComplexCylinderFreeOrbit : Opens NormalizationComplexCylinderOrbit :=
  ⟨(range normalizationRealCylinderFixedOrbit)ᶜ,
    normalizationRealCylinderFixedOrbit_isClosed_range.isOpen_compl⟩

theorem normalizationComplexCylinderOrbitProjection_mem_free_iff (p : NormalizationComplexCylinder) :
    normalizationComplexCylinderOrbitProjection p ∈ normalizationComplexCylinderFreeOrbit ↔
      normalizationComplexCylinderReflection p ≠ p :=
  not_congr (normalizationComplexCylinderOrbitProjection_mem_fixed_iff p)

/-- The two outer faces give one copy of the original normalization;
the positive-time representative is unique. -/
def normalizationComplexCylinderPositiveBoundary (z : Z) : NormalizationComplexCylinderOrbit :=
  normalizationComplexCylinderOrbitProjection (z, ⟨1, by norm_num⟩)

theorem normalizationComplexCylinderPositiveBoundary_injective :
    Injective normalizationComplexCylinderPositiveBoundary := by
  intro y z h
  rcases (involutionOrbitMap_eq_iff normalizationComplexCylinderReflection
    normalizationComplexCylinderReflection_involutive (y, ⟨1, by norm_num⟩)
    (z, ⟨1, by norm_num⟩)).mp h with h' | h'
  · exact (congrArg Prod.fst h').symm
  · have ht := congrArg (fun p : NormalizationComplexCylinder => p.2.val) h'
    change (1 : ℝ) = -1 at ht
    norm_num at ht

end

end Uniruledness.AbelianCover
