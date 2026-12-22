import Uniruledness.AbelianCover.ToricRealCylinderIsolatedChart
import Uniruledness.AbelianCover.CollaredOpenOverlapGluing

/-!
# The compact Hausdorff toric cylinder quotient with its isolated singularity resolved
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology TopologicalSpace Uniruledness.AppendixA
open scoped Topology LinearAlgebra.Projectivization

noncomputable section

private abbrev X := ToricRealCylinder
private abbrev Q := ToricRealCylinderOrbit
private abbrev E := ↥complexQuadraticResolution

local instance toricRealCylinderResolvedTopologyLocalInstance1 : T2Space Q := toricRealCylinderOrbit_t2Space
local instance toricRealCylinderResolvedTopologyLocalInstance2 : CompactSpace Q := toricRealCylinderOrbit_compactSpace
local instance toricRealCylinderResolvedTopologyLocalInstance3 : T2Space (ℙ ℂ (Fin 2 → ℂ)) := complexProjectivization_t2Space (Fin 2)

/-- The orbit space with its single isolated singular orbit removed. -/
def toricRealCylinderPuncturedOrbit : Opens Q := ⟨{toricRealCylinderIsolatedOrbit}ᶜ, isOpen_compl_singleton⟩

private abbrev L := ↥toricRealCylinderPuncturedOrbit
private abbrev N := ↥(toricRealCylinderResolutionOpen (1 / 4 : ℝ))

private theorem orbit_eq_center_iff (p : X) :
    toricRealCylinderOrbitProjection p = toricRealCylinderIsolatedOrbit ↔ p = toricRealCylinderIsolatedPoint := by
  change toricRealCylinderOrbitProjection p = toricRealCylinderOrbitProjection toricRealCylinderIsolatedPoint ↔ _
  rw [eq_comm (a := toricRealCylinderOrbitProjection p),
    show toricRealCylinderOrbitProjection toricRealCylinderIsolatedPoint = toricRealCylinderOrbitProjection p ↔
      p = toricRealCylinderIsolatedPoint ∨ p = toricRealCylinderSign toricRealCylinderIsolatedPoint from
      involutionOrbitMap_eq_iff toricRealCylinderSign toricRealCylinderSign_involutive _ _,
    toricRealCylinderIsolatedPoint_fixed, or_self]

/-- A reference point in the chosen punctured isolated coordinate ball. -/
private def isolatedReference : toricRealCylinderIsolatedPuncturedBall (1 / 4) := by
  let p : X := (toricRealSignIsolatedPoint, ⟨1 / 8, by norm_num⟩)
  have hT : (1 / 8 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  let q : toricRealCylinderIsolatedDomain := ⟨p, (toricRealVertexChart 7).map_target (by simp), hT⟩
  have hZ : toricRealVertexChart 7 p.1 = 0 := (toricRealVertexChart 7).right_inv (by simp)
  have hRaw : toricRealCylinderIsolatedRawCoordinates q = ((1 / 8 : ℂ), (0 : ℂ)) := by
    change (Complex.equivRealProdCLM.symm (1 / 8, toricRealVertexChart 7 p.1 0),
      Complex.equivRealProdCLM.symm (toricRealVertexChart 7 p.1 1, toricRealVertexChart 7 p.1 2)) = _
    rw [hZ]
    apply Prod.ext <;> apply Complex.ext <;> norm_num
  have hRad : complexPairRadiusSquared (toricRealCylinderIsolatedRawCoordinates q) < (1 / 4 : ℝ) ^ 2 := by
    rw [hRaw]
    norm_num [complexPairRadiusSquared, Complex.norm_div]
  refine ⟨p, ⟨⟨q, hRad, rfl⟩, ?_⟩⟩
  intro he
  have ht := congrArg (fun t : X => t.2.val) he
  change (1 / 8 : ℝ) = 0 at ht
  norm_num at ht

private def isolatedChart := toricRealCylinderIsolatedResolutionOrbitChart (1 / 4) isolatedReference

private def leftReference : L :=
  ⟨toricRealCylinderOrbitProjection isolatedReference.val,
    fun he => isolatedReference.property.2 ((orbit_eq_center_iff isolatedReference.val).mp he)⟩

private theorem ref_mem_chart : leftReference.val ∈ isolatedChart.source := by
  change toricRealCylinderOrbitProjection isolatedReference.val ∈ (toricRealCylinderIsolatedResolutionOrbitChart (1 / 4) isolatedReference).source
  rw [toricRealCylinderIsolatedResolutionOrbitChart_source]
  exact mem_image_of_mem _ isolatedReference.property

private def rightReference : N := by
  refine ⟨isolatedChart leftReference.val, ?_⟩
  have h := isolatedChart.map_source ref_mem_chart
  change isolatedChart leftReference.val ∈ (toricRealCylinderIsolatedResolutionOrbitChart (1 / 4) isolatedReference).target at h
  rw [toricRealCylinderIsolatedResolutionOrbitChart_target (1 / 4) (by norm_num) (by norm_num)] at h
  exact h.1

/-- The isolated-resolution overlap, restricted to the punctured orbit
and the open resolution disk. -/
def toricRealCylinderResolutionOverlap : OpenPartialHomeomorph L N :=
  ((toricRealCylinderPuncturedOrbit.openPartialHomeomorphSubtypeCoe ⟨leftReference⟩).trans isolatedChart).trans
    ((toricRealCylinderResolutionOpen (1 / 4)).openPartialHomeomorphSubtypeCoe ⟨rightReference⟩).symm

private theorem isolatedChart_source_iff (p : Q) :
    p ∈ isolatedChart.source ↔ p ∈ toricRealCylinderOrbitProjection '' toricRealCylinderIsolatedBall (1 / 4) ∧
      p ≠ toricRealCylinderIsolatedOrbit := by
  rw [show isolatedChart.source = toricRealCylinderOrbitProjection '' toricRealCylinderIsolatedPuncturedBall (1 / 4) from
    toricRealCylinderIsolatedResolutionOrbitChart_source _ _]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨q, hq.1, rfl⟩, fun he => hq.2 ((orbit_eq_center_iff q).mp he)⟩
  · rintro ⟨⟨q, hq, rfl⟩, hn⟩
    exact ⟨q, ⟨hq, fun he => hn ((orbit_eq_center_iff q).mpr he)⟩, rfl⟩

private theorem overlap_source_iff (p : L) :
    p ∈ toricRealCylinderResolutionOverlap.source ↔ p.val ∈ isolatedChart.source := by
  let a := toricRealCylinderPuncturedOrbit.openPartialHomeomorphSubtypeCoe ⟨leftReference⟩
  let b := (toricRealCylinderResolutionOpen (1 / 4)).openPartialHomeomorphSubtypeCoe ⟨rightReference⟩
  have hA : a.source = univ := Opens.openPartialHomeomorphSubtypeCoe_source _ _
  have hB : b.target = (toricRealCylinderResolutionOpen (1 / 4) : Set E) :=
    Opens.openPartialHomeomorphSubtypeCoe_target _ _
  change p ∈ ((a.trans isolatedChart).trans b.symm).source ↔ _
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source, hA, univ_inter,
    OpenPartialHomeomorph.symm_source, hB]
  change (p.val ∈ isolatedChart.source ∧ isolatedChart p.val ∈ toricRealCylinderResolutionOpen (1 / 4)) ↔ _
  refine ⟨And.left, fun hp => ⟨hp, ?_⟩⟩
  have h := isolatedChart.map_source hp
  change isolatedChart p.val ∈ (toricRealCylinderIsolatedResolutionOrbitChart (1 / 4) isolatedReference).target at h
  rw [toricRealCylinderIsolatedResolutionOrbitChart_target (1 / 4) (by norm_num) (by norm_num)] at h
  exact h.1

private theorem overlap_target_iff (p : N) :
    p ∈ toricRealCylinderResolutionOverlap.target ↔ p.val ∈ isolatedChart.target := by
  let a := toricRealCylinderPuncturedOrbit.openPartialHomeomorphSubtypeCoe ⟨leftReference⟩
  let b := (toricRealCylinderResolutionOpen (1 / 4)).openPartialHomeomorphSubtypeCoe ⟨rightReference⟩
  have hA : a.target = (toricRealCylinderPuncturedOrbit : Set Q) :=
    Opens.openPartialHomeomorphSubtypeCoe_target _ _
  have hB : b.source = univ := Opens.openPartialHomeomorphSubtypeCoe_source _ _
  change p ∈ ((a.trans isolatedChart).trans b.symm).target ↔ _
  rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target, hB, univ_inter,
    OpenPartialHomeomorph.trans_target, hA]
  change (p.val ∈ isolatedChart.target ∧ isolatedChart.symm p.val ∈ toricRealCylinderPuncturedOrbit) ↔ _
  refine ⟨And.left, fun hp => ⟨hp, ?_⟩⟩
  have h := isolatedChart.map_target hp
  exact (isolatedChart_source_iff _).mp h |>.2

/-- The overlap source is exactly the strict sublevel of the global radial invariant
in the punctured orbit space. -/
theorem toricRealCylinderResolutionOverlap_source :
    toricRealCylinderResolutionOverlap.source =
      (fun p : L => toricRealCylinderOrbitRadial p.val) ⁻¹' Iio ((1 / 4 : ℝ) ^ 4) := by
  ext p
  rw [overlap_source_iff, isolatedChart_source_iff, ← toricRealCylinderOrbitRadial_lt_iff (1 / 4) (by norm_num) (by norm_num)]
  exact ⟨And.left, fun h => ⟨h, p.property⟩⟩

/-- The overlap target is precisely the complement of the exceptional line
in the retained open resolution disk. -/
theorem toricRealCylinderResolutionOverlap_target :
    toricRealCylinderResolutionOverlap.target =
      (fun p : N => complexQuadraticResolutionNormSquared p.val.val) ⁻¹' Ioi 0 := by
  ext p
  rw [overlap_target_iff, show isolatedChart.target =
    (toricRealCylinderResolutionOpen (1 / 4) : Set E) ∩ complexQuadraticResolutionExceptionalᶜ from
    toricRealCylinderIsolatedResolutionOrbitChart_target (1 / 4) (by norm_num) (by norm_num) isolatedReference]
  have hNonneg : 0 ≤ complexQuadraticResolutionNormSquared p.val.val := by
    unfold complexQuadraticResolutionNormSquared
    positivity
  change (p.val ∈ toricRealCylinderResolutionOpen (1 / 4) ∧ p.val.val.2 ≠ 0) ↔
    0 < complexQuadraticResolutionNormSquared p.val.val
  exact ⟨fun h => lt_of_le_of_ne hNonneg (fun he => h.2 ((complexQuadraticResolutionNormSquared_eq_zero_iff p.val).mp he.symm)),
    fun h => ⟨p.property, fun he => (ne_of_gt h) ((complexQuadraticResolutionNormSquared_eq_zero_iff p.val).mpr he)⟩⟩

/-- The actual overlap preserves the continuous radial coordinate. -/
theorem toricRealCylinderResolutionOverlap_radial (p : L) (hp : p ∈ toricRealCylinderResolutionOverlap.source) :
    toricRealCylinderOrbitRadial p.val =
      complexQuadraticResolutionNormSquared (toricRealCylinderResolutionOverlap p).val.val := by
  have hp' := (overlap_source_iff p).mp hp
  have h := isolatedChart.map_source hp'
  have ht : isolatedChart p.val ∈ toricRealCylinderResolutionOpen (1 / 4) := by
    change isolatedChart p.val ∈ (toricRealCylinderIsolatedResolutionOrbitChart (1 / 4) isolatedReference).target at h
    rw [toricRealCylinderIsolatedResolutionOrbitChart_target (1 / 4) (by norm_num) (by norm_num)] at h
    exact h.1
  let b := (toricRealCylinderResolutionOpen (1 / 4)).openPartialHomeomorphSubtypeCoe ⟨rightReference⟩
  have hEq : (toricRealCylinderResolutionOverlap p).val = isolatedChart p.val := by
    change (b.symm (isolatedChart p.val)).val = isolatedChart p.val
    have ht' : isolatedChart p.val ∈ b.target := by
      rw [Opens.openPartialHomeomorphSubtypeCoe_target]
      exact ht
    exact b.right_inv ht'
  rw [hEq]
  exact toricRealCylinderIsolatedResolutionOrbitChart_radial (1 / 4) (by norm_num) (by norm_num)
    isolatedReference p.val hp'

/-- The actual topological replacement of the singular orbit by the
quadratic resolution, using an open overlap. -/
abbrev ToricRealCylinderResolved := OpenOverlapGlue toricRealCylinderResolutionOverlap

private theorem leftCore_compact :
    IsCompact {p : L | (1 / 8 : ℝ) ^ 4 ≤ toricRealCylinderOrbitRadial p.val} := by
  let K : Set Q := {p | (1 / 8 : ℝ) ^ 4 ≤ toricRealCylinderOrbitRadial p}
  have hK : IsCompact K := (isClosed_le continuous_const toricRealCylinderOrbitRadial_continuous).isCompact
  have hImage : Subtype.val '' {p : L | (1 / 8 : ℝ) ^ 4 ≤ toricRealCylinderOrbitRadial p.val} = K := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hp
      have hp' : p ∈ toricRealCylinderPuncturedOrbit := by
        intro h
        change p = toricRealCylinderIsolatedOrbit at h
        change (1 / 8 : ℝ) ^ 4 ≤ toricRealCylinderOrbitRadial p at hp
        rw [h, toricRealCylinderOrbitRadial_center] at hp
        norm_num at hp
      exact ⟨⟨p, hp'⟩, hp, rfl⟩
  exact (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr (hImage.symm ▸ hK)

private theorem rightCore_compact :
    IsCompact {p : N | complexQuadraticResolutionNormSquared p.val.val ≤ (1 / 8 : ℝ) ^ 4} := by
  let K := complexQuadraticResolutionDisk ((1 / 8 : ℝ) ^ 2)
  have hK : IsCompact K := complexQuadraticResolutionDisk_isCompact _ (by positivity)
  have hImage : Subtype.val '' {p : N | complexQuadraticResolutionNormSquared p.val.val ≤ (1 / 8 : ℝ) ^ 4} = K := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      change complexQuadraticResolutionNormSquared x.val.val ≤ ((1 / 8 : ℝ) ^ 2) ^ 2
      change complexQuadraticResolutionNormSquared x.val.val ≤ (1 / 8 : ℝ) ^ 4 at hx
      simpa only [← pow_mul] using hx
    · intro hp
      have hp' : complexQuadraticResolutionNormSquared p.val ≤ (1 / 8 : ℝ) ^ 4 := by
        change complexQuadraticResolutionNormSquared p.val ≤ ((1 / 8 : ℝ) ^ 2) ^ 2 at hp
        simpa only [← pow_mul] using hp
      have hx : p ∈ toricRealCylinderResolutionOpen (1 / 4) := by
        change complexQuadraticResolutionNormSquared p.val < (1 / 4 : ℝ) ^ 4
        exact hp'.trans_lt (by norm_num)
      exact ⟨⟨p, hx⟩, hp', rfl⟩
  exact (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr (hImage.symm ▸ hK)

/-- Resolving the isolated orbit by its explicit quadratic resolution
gives a compact Hausdorff topological space. -/
theorem toricRealCylinderResolved_compactHausdorff :
    CompactSpace ToricRealCylinderResolved ∧ T2Space ToricRealCylinderResolved :=
  collaredOpenOverlapGlue_compactHausdorff toricRealCylinderResolutionOverlap
    (fun p : L => toricRealCylinderOrbitRadial p.val) (fun p : N => complexQuadraticResolutionNormSquared p.val.val)
    (toricRealCylinderOrbitRadial_continuous.comp continuous_subtype_val)
    (complexQuadraticResolutionNormSquared_continuous.comp (continuous_subtype_val.comp continuous_subtype_val))
    0 ((1 / 8 : ℝ) ^ 4) ((1 / 4 : ℝ) ^ 4) (by norm_num) (by norm_num) (fun p => p.property)
    toricRealCylinderResolutionOverlap_source toricRealCylinderResolutionOverlap_target
    toricRealCylinderResolutionOverlap_radial leftCore_compact rightCore_compact

/-- Each point of the isolated-resolution overlap has a representative in the
actual punctured cylinder normal ball. -/
theorem toricRealCylinderResolutionOverlap_exists_representative (p : L) (hp : p ∈ toricRealCylinderResolutionOverlap.source) :
    ∃ x : toricRealCylinderIsolatedPuncturedBall (1 / 4), p.val = toricRealCylinderOrbitProjection x.val := by
  have h := (overlap_source_iff p).mp hp
  change p.val ∈ (toricRealCylinderIsolatedResolutionOrbitChart (1 / 4) isolatedReference).source at h
  rw [toricRealCylinderIsolatedResolutionOrbitChart_source] at h
  obtain ⟨x, hx, he⟩ := h
  exact ⟨⟨x, hx⟩, he.symm⟩

/-- The actual gluing map on a representative of the punctured normal
ball is exactly the ordinary quadratic resolution lift. -/
theorem toricRealCylinderResolutionOverlap_apply (p : L) (x : toricRealCylinderIsolatedPuncturedBall (1 / 4))
    (hx : p.val = toricRealCylinderOrbitProjection x.val) :
    (toricRealCylinderResolutionOverlap p).val = toricRealCylinderIsolatedResolutionCoordinates (1 / 4) x := by
  have hp : p.val ∈ isolatedChart.source := by
    change p.val ∈ (toricRealCylinderIsolatedResolutionOrbitChart (1 / 4) isolatedReference).source
    rw [toricRealCylinderIsolatedResolutionOrbitChart_source, hx]
    exact mem_image_of_mem _ x.property
  have ht := isolatedChart.map_source hp
  have hT : isolatedChart p.val ∈ toricRealCylinderResolutionOpen (1 / 4) := by
    change isolatedChart p.val ∈ (toricRealCylinderIsolatedResolutionOrbitChart (1 / 4) isolatedReference).target at ht
    rw [toricRealCylinderIsolatedResolutionOrbitChart_target (1 / 4) (by norm_num) (by norm_num)] at ht
    exact ht.1
  let b := (toricRealCylinderResolutionOpen (1 / 4)).openPartialHomeomorphSubtypeCoe ⟨rightReference⟩
  have hEq : (toricRealCylinderResolutionOverlap p).val = isolatedChart p.val := by
    change (b.symm (isolatedChart p.val)).val = isolatedChart p.val
    have ht' : isolatedChart p.val ∈ b.target := by rw [Opens.openPartialHomeomorphSubtypeCoe_target]; exact hT
    exact b.right_inv ht'
  rw [hEq, hx]
  exact (toricRealCylinderIsolatedResolutionOrbitData (1 / 4)).chart_apply toricRealCylinderSign
    toricRealCylinderSign_involutive toricRealCylinderSign_continuous isolatedReference x

/-- Every representative in the chosen isolated punctured ball gives a
point in the source of the resolution overlap. -/
theorem toricRealCylinderResolutionOverlap_mem_source_of_representative (p : L)
    (x : toricRealCylinderIsolatedPuncturedBall (1 / 4)) (hx : p.val = toricRealCylinderOrbitProjection x.val) :
    p ∈ toricRealCylinderResolutionOverlap.source := by
  apply (overlap_source_iff p).mpr
  change p.val ∈ (toricRealCylinderIsolatedResolutionOrbitChart (1 / 4) isolatedReference).source
  rw [toricRealCylinderIsolatedResolutionOrbitChart_source, hx]
  exact mem_image_of_mem _ x.property

end

end Uniruledness.AbelianCover
