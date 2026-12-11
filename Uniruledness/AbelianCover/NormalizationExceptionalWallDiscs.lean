import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Uniruledness.AbelianCover.NormalizationExceptionalWallEmbedding

/-!
# The two compact discs in the exceptional sphere
-/

namespace Uniruledness.AbelianCover

open Set Topology Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization OnePoint

noncomputable section

/-- The image of the closed unit disc in either of the affine lifts. -/
def normalizationExceptionalWallDisc (e : Fin 2) : Set normalizationComplexPoints :=
  normalizationExceptionalWallAffineLift e '' Metric.closedBall (0 : ℂ) 1

theorem normalizationExceptionalWallDisc_isClosed (e : Fin 2) :
    IsClosed (normalizationExceptionalWallDisc e) :=
  by
    letI : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) :=
      complexProjectivization_t2Space ToricHomogeneousIndex
    letI : T2Space (ℙ ℂ (Fin 4 → ℂ)) := complexProjectivization_t2Space (Fin 4)
    exact ((isCompact_closedBall (0 : ℂ) 1).image (normalizationExceptionalWallAffineLift e).continuous).isClosed

/-- The two disc images cover the actual compact exceptional curve. -/
theorem normalizationExceptionalWallSphere_range_eq_discs :
    Set.range normalizationExceptionalWallSphere =
      normalizationExceptionalWallDisc 0 ∪ normalizationExceptionalWallDisc 1 := by
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    induction z using OnePoint.rec with
    | infty =>
      right
      exact ⟨0, by simp, normalizationExceptionalWallSphere_infty.symm⟩
    | coe z =>
      by_cases hz : ‖z‖ ≤ 1
      · left
        exact ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hz,
          (normalizationExceptionalWallSphere_coe z).symm⟩
      · right
        have hLarge : 1 ≤ ‖z‖ := le_of_lt (lt_of_not_ge hz)
        have hz' : z ≠ 0 := by
          intro h
          norm_num [h] at hLarge
        have hInv : ‖z⁻¹‖ ≤ 1 := by
          rw [norm_inv]
          simpa using (inv_le_inv₀ (zero_lt_one.trans_le hLarge) zero_lt_one).2 hLarge
        refine ⟨z⁻¹, by simpa [Metric.mem_closedBall, dist_zero_right] using hInv, ?_⟩
        rw [normalizationExceptionalWallSphere_coe, normalizationExceptionalWallAffineLift_inv z hz']
  · rintro (⟨z, _, rfl⟩ | ⟨z, _, rfl⟩)
    · exact ⟨(z : OnePoint ℂ), normalizationExceptionalWallSphere_coe z⟩
    · by_cases hz : z = 0
      · subst z
        exact ⟨∞, normalizationExceptionalWallSphere_infty⟩
      · refine ⟨(z⁻¹ : ℂ), ?_⟩
        rw [normalizationExceptionalWallSphere_coe,
          normalizationExceptionalWallAffineLift_inv z⁻¹ (inv_ne_zero hz), inv_inv]

/-- The two compact discs meet exactly on the exceptional-wall equator. -/
theorem normalizationExceptionalWallDisc_inter :
    normalizationExceptionalWallDisc 0 ∩ normalizationExceptionalWallDisc 1 =
      normalizationExceptionalWallAffineLift 0 '' Metric.sphere (0 : ℂ) 1 := by
  ext q
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, ⟨w, hw, hEq⟩⟩
    have hw' : w ≠ 0 := by
      intro h
      subst w
      have hPoint : normalizationExceptionalWallSphere (z : OnePoint ℂ) =
          normalizationExceptionalWallSphere ∞ := by
        rw [normalizationExceptionalWallSphere_coe, normalizationExceptionalWallSphere_infty, hEq]
      have hImpossible := normalizationExceptionalWallSphere_injective hPoint
      simpa using hImpossible
    have hGlue := normalizationExceptionalWallAffineLift_inv w⁻¹ (inv_ne_zero hw')
    rw [inv_inv] at hGlue
    have hPoint : normalizationExceptionalWallSphere (z : OnePoint ℂ) =
        normalizationExceptionalWallSphere (w⁻¹ : ℂ) := by
      rw [normalizationExceptionalWallSphere_coe, normalizationExceptionalWallSphere_coe, hGlue, hEq]
    have hZW : z = w⁻¹ := OnePoint.coe_injective (normalizationExceptionalWallSphere_injective hPoint)
    have hProd : ‖z‖ * ‖w‖ = 1 := by
      rw [hZW, ← norm_mul, inv_mul_cancel₀ hw', norm_one]
    have hzLe : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hwLe : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hUnit : ‖z‖ = 1 := by
      nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hwLe)]
    exact ⟨z, by simpa [Metric.mem_sphere, dist_zero_right] using hUnit, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hUnit : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hz' : z ≠ 0 := by
      intro h
      simpa [h] using hUnit
    refine ⟨⟨z, by simp [Metric.mem_closedBall, dist_zero_right, hUnit], rfl⟩,
      ⟨z⁻¹, by simp [Metric.mem_closedBall, dist_zero_right, norm_inv, hUnit], ?_⟩⟩
    exact (normalizationExceptionalWallAffineLift_inv z hz').symm

private abbrev D := Metric.closedBall (0 : ℂ) 1
private abbrev S := Metric.sphere (0 : ℂ) 1

theorem exceptionalWallUnitDisk_simplyConnected : SimplyConnectedSpace D := by
  letI : ContractibleSpace D := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  infer_instance

theorem exceptionalWallUnitDisk_locallyPathConnected : LocallyPathConnectedSpace D := by
  apply LocallyPathConnectedSpace.of_bases (fun _ => Metric.nhds_basis_ball)
  intro z ε hε
  have hImage : (Subtype.val : D → ℂ) '' Metric.ball z ε =
      D ∩ Metric.ball z.val ε := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.property, hu⟩
    · rintro ⟨hD, hB⟩
      exact ⟨⟨w, hD⟩, hB, rfl⟩
  rw [IsInducing.subtypeVal.isPathConnected_iff, hImage]
  exact ((convex_closedBall (0 : ℂ) 1).inter (convex_ball z.val ε)).isPathConnected
    ⟨z.val, z.property, Metric.mem_ball_self hε⟩

private theorem exceptionalWallEquator_ne_zero (z : S) : z.val ≠ 0 := by
  have hUnit : ‖z.val‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using z.property
  intro h
  simpa [h] using hUnit

/-- The equator embedded in the left closed disc. -/
def exceptionalWallLeftBoundary : C(S, D) :=
  ⟨fun z => ⟨z.val, Metric.sphere_subset_closedBall z.property⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The equator embedded in the right closed disc by inversion. -/
def exceptionalWallRightBoundary : C(S, D) := by
  have hMem (z : S) : z.val⁻¹ ∈ D := by
    have hUnit : ‖z.val‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using z.property
    simp [Metric.mem_closedBall, dist_zero_right, norm_inv, hUnit]
  exact ⟨fun z => ⟨z.val⁻¹, hMem z⟩,
    ((continuous_subtype_val : Continuous (fun z : S => z.val)).inv₀ exceptionalWallEquator_ne_zero).subtype_mk
      hMem⟩

theorem normalizationExceptionalWallBoundaries_agree (z : S) :
    normalizationExceptionalWallAffineLift 0 (exceptionalWallLeftBoundary z).val =
      normalizationExceptionalWallAffineLift 1 (exceptionalWallRightBoundary z).val := by
  change normalizationExceptionalWallAffineLift 0 z.val = normalizationExceptionalWallAffineLift 1 z.val⁻¹
  exact normalizationExceptionalWallAffineLift_inv z.val (exceptionalWallEquator_ne_zero z)

end

end Uniruledness.AbelianCover
