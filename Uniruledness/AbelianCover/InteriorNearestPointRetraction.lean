import Uniruledness.AbelianCover.BoundarylessInteriorAtlas
import Uniruledness.AbelianCover.SmoothRetractionSubmersion

/-! The nearest point to a compact embedded manifold with corners is
smooth near its interior image and retracts onto its native smooth
interior. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {D E H M : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ D H) [IsManifold I ∞ M]
  [CompactSpace M] [Nonempty M] [T2Space M] [Nonempty (manifoldInteriorOpen I (M := M))]

/-- Lift the nearest point to the native interior wherever it lies
there. Its value away from that domain is immaterial. -/
def interiorNearestPoint (e : C(M, E)) (y : E) : manifoldInteriorOpen I (M := M) := by
  classical
  exact if h : compactNearestPoint e y ∈ I.interior M then ⟨compactNearestPoint e y, h⟩
    else Classical.choice inferInstance

omit [FiniteDimensional ℝ D] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [T2Space M] in
theorem interiorNearestPoint_val (e : C(M, E)) {y : E}
    (hy : compactNearestPoint e y ∈ I.interior M) :
    (interiorNearestPoint I e y).val = compactNearestPoint e y := by
  simp [interiorNearestPoint, hy]

theorem interiorNearestPoint_leftInverse (e : C(M, E)) (hInject : Injective e)
    (p : manifoldInteriorOpen I (M := M)) :
    interiorNearestPoint I e (e p.val) = p := by
  have hp := compactNearestPoint_leftInverse e hInject p.val
  apply Subtype.ext
  exact (interiorNearestPoint_val I e (hp.symm ▸ p.property)).trans hp

set_option maxHeartbeats 6500000 in
/-- The compact nearest-point map to a manifold with corners is a
smooth submersion on a neighborhood of the image of the interior,
with values in the native Euclidean interior manifold. -/
theorem interiorNearestPoint_smooth_submersion_on_neighborhood
    (e : C(M, E)) (he : ContMDiff I 𝓘(ℝ, E) ∞ e) (hInject : Injective e)
    (hImm : ∀ p, Injective (mvfderiv I e p)) :
    letI : ChartedSpace D (manifoldInteriorOpen I (M := M)) := boundarylessInteriorChartedSpace I
    ∃ U : Set E, IsOpen U ∧ range (e ∘ (Subtype.val : manifoldInteriorOpen I (M := M) → M)) ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ (interiorNearestPoint I e) U ∧
      ∀ y ∈ U, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, D) (interiorNearestPoint I e) y) := by
  let : ChartedSpace D (manifoldInteriorOpen I (M := M)) := boundarylessInteriorChartedSpace I
  have : IsManifold 𝓘(ℝ, D) ∞ (manifoldInteriorOpen I (M := M)) := boundarylessInterior_isManifold I
  let r := compactNearestPoint e
  let R := interiorNearestPoint I e
  let Eint : manifoldInteriorOpen I (M := M) → E := e ∘ Subtype.val
  have hEint : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ Eint := he.comp (boundarylessInterior_contMDiff_inclusion I)
  have hLocal (p : manifoldInteriorOpen I (M := M)) : ∃ U : Set E, IsOpen U ∧ e p.val ∈ U ∧
      ∀ y ∈ U, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ R y := by
    let c := boundarylessInteriorAmbientChart I p.val
    let d := interiorChart I p
    let t := c p.val
    have hp : p.val ∈ c.source :=
      (mem_boundarylessInteriorAmbientChart_source_iff I p.val p.val).mpr ⟨mem_extChartAt_source _, p.property⟩
    have ht : t ∈ c.target := c.map_source hp
    have hCT : c.target = interior (extChartAt I p.val).target := boundarylessInteriorAmbientChart_target I p.val
    have hsAt (z : D) (hz : z ∈ c.target) : ContMDiffAt 𝓘(ℝ, D) I ∞ c.symm z :=
      ((contMDiffOn_extChartAt_symm (I := I) p.val).mono
        (fun _ h => interior_subset (hCT ▸ h)) z hz).contMDiffAt (c.open_target.mem_nhds hz)
    have hc (z : D) (hz : z ∈ c.target) : ContDiffAt ℝ ∞ (e ∘ c.symm) z :=
      ((he _).comp z (hsAt z hz)).contDiffAt
    have hInv : (mfderiv 𝓘(ℝ, D) I c.symm t).IsInvertible := by
      have ht' : t ∈ (extChartAt I p.val).target := interior_subset (hCT ▸ ht)
      have htI : range I ∈ 𝓝 t :=
        mem_of_superset (isOpen_interior.mem_nhds
          ((chartAt H p.val).interior_extend_target_subset_interior_range (hCT ▸ ht))) interior_subset
      have h := isInvertible_mfderivWithin_extChartAt_symm ht'
      rwa [mfderivWithin_of_mem_nhds htI] at h
    have hEq : fderiv ℝ (e ∘ c.symm) t =
        (mvfderiv I e (c.symm t)).comp (mfderiv 𝓘(ℝ, D) I c.symm t) := by
      ext v
      have h := mvfderiv_comp_apply t ((he _).mdifferentiableAt (by simp))
        ((hsAt t ht).mdifferentiableAt (by simp)) (show TangentSpace 𝓘(ℝ, D) t from v)
      rw [mvfderiv_eq_fderiv] at h
      exact h
    have hInj : Injective (fderiv ℝ (e ∘ c.symm) t) := hEq ▸ (hImm _).comp hInv.injective
    obtain ⟨U, hU, hpU, hChart⟩ := compactNearestPoint_smooth_in_chart e hInject c hp hc hInj
    refine ⟨U, hU, hpU, fun y hy => ?_⟩
    obtain ⟨hySrc, hySmooth⟩ := hChart y hy
    have hyT : c (r y) ∈ d.target := (boundarylessInteriorChart_target I p).symm ▸ c.map_source hySrc
    have hd : ContMDiffAt 𝓘(ℝ, D) 𝓘(ℝ, D) ∞ d.symm (c (r y)) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, D)) (n := ∞) (x := p) _ hyT).contMDiffAt
        (d.open_target.mem_nhds hyT)
    have hEvent : R =ᶠ[𝓝 y] d.symm ∘ (c ∘ r) := by
      filter_upwards [hU.eventually_mem hy] with z hz
      have hzSrc := (hChart z hz).1
      have hzT : c (r z) ∈ d.target := (boundarylessInteriorChart_target I p).symm ▸ c.map_source hzSrc
      apply Subtype.ext
      change (interiorNearestPoint I e z).val = (d.symm (c (r z))).val
      rw [interiorNearestPoint_val I e ((mem_boundarylessInteriorAmbientChart_source_iff I p.val (r z)).mp hzSrc).2,
        boundarylessInteriorChart_symm_val I p hzT]
      exact (c.left_inv hzSrc).symm
    exact (hd.comp y hySmooth.contMDiffAt).congr_of_eventuallyEq hEvent
  let V := {y | ∃ U : Set E, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ R z}
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨U, hU, hy, hS⟩
    exact mem_of_superset (hU.mem_nhds hy) (fun z hz => ⟨U, hU, hz, hS⟩)
  have hImage : range Eint ⊆ V := by
    rintro _ ⟨p, rfl⟩
    exact hLocal p
  have hR : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ R V := by
    rintro y ⟨U, _, hy, hS⟩
    exact (hS y hy).contMDiffWithinAt
  have hLeft : R ∘ Eint = id := funext (interiorNearestPoint_leftInverse I e hInject)
  obtain ⟨U, hU, hRange, _, hSmooth, hSub⟩ :=
    smooth_retraction_exists_submersion_neighborhood hEint hLeft hV hImage hR
  exact ⟨U, hU, hRange, hSmooth, hSub⟩

end

end Uniruledness.AbelianCover
