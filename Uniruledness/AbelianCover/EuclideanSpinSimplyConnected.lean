import Uniruledness.AbelianCover.EuclideanSpinStabilizer
import Uniruledness.AbelianCover.EuclideanSpinThree
import Uniruledness.AbelianCover.SimplyConnectedActionCharts

/-! The Euclidean Spin group is simply connected in every rank at
least three, by the two spherical orbit charts and induction on rank. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Set Submodule Topology
open scoped InnerProductSpace

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev A (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  CliffordAlgebra (negativeInnerProductForm E)
private abbrev S (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  spinGroup (negativeInnerProductForm E)
private abbrev U (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev W (p : U E) := (ℝ ∙ p.val)ᗮ

local instance euclideanSpinSimplyConnectedNormedGroup : NormedAddCommGroup (A E) := euclideanCliffordNormedGroup E
local instance euclideanSpinSimplyConnectedNormedSpace : NormedSpace ℝ (A E) := euclideanCliffordNormedSpace E
local instance euclideanSpinSimplyConnectedTopologicalGroup : IsTopologicalGroup (S E) := euclideanSpin_isTopologicalGroup

private def unitOfPositiveFinrank (h : 0 < Module.finrank ℝ E) : U E :=
  ⟨stdOrthonormalBasis ℝ E ⟨0, h⟩, mem_sphere_zero_iff_norm.mpr
    ((stdOrthonormalBasis ℝ E).norm_eq_one _)⟩

private def antipodeSpin (p : U E) (w : U (W p)) : S E :=
  euclideanSpinReflectionPair p ⟨w.val.val, mem_sphere_zero_iff_norm.mpr (norm_eq_of_mem_sphere w)⟩

private theorem antipodeSpin_smul (p : U E) (w : U (W p)) : antipodeSpin p w • p = -p := by
  apply Subtype.ext
  change ((euclideanSpinReflectionPair p _ ) • p : U E).val = -p.val
  rw [euclideanSpinReflectionPair_smul, euclideanUnitReflection_formula _ p.val]
  have h : ⟪w.val.val, p.val⟫_ℝ = 0 := mem_orthogonal_singleton_iff_inner_left.mp w.val.property
  change euclideanUnitReflection p (-(2 * ⟪w.val.val, p.val⟫_ℝ) • w.val.val + p.val) = -p.val
  rw [h, mul_zero, neg_zero, zero_smul, zero_add, euclideanUnitReflection_formula,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p]
  module

private def spinOrbitChart (p : U E) (b : Bool) : Set (U E) := {if b then p else -p}ᶜ

private def antipodeChartPoint (p : U E) (y : ↥(spinOrbitChart p true)) :
    {v : U E // v ≠ -(-p)} :=
  ⟨y.val, fun h => y.property (h.trans (neg_neg p))⟩

private def spinOrbitChartSection (p : U E) (w : U (W p)) (b : Bool) :
    C(↥(spinOrbitChart p b), S E) := by
  cases b
  · exact euclideanSpinSphereSection p
  · exact ⟨fun y => euclideanSpinSphereSection (-p) (antipodeChartPoint p y) * antipodeSpin p w,
      (euclideanSpinSphereSection (-p)).continuous.comp (continuous_subtype_val.subtype_mk _) |>.mul continuous_const⟩

private theorem spinOrbitChartSection_smul (p : U E) (w : U (W p)) (b : Bool)
    (y : ↥(spinOrbitChart p b)) : spinOrbitChartSection p w b y • p = y.val := by
  cases b
  · exact euclideanSpinSphereSection_smul p y
  · change (euclideanSpinSphereSection (-p) (antipodeChartPoint p y) * antipodeSpin p w) • p = y.val
    rw [mul_smul, antipodeSpin_smul]
    exact euclideanSpinSphereSection_smul (-p) (antipodeChartPoint p y)

set_option maxHeartbeats 2000000 in
private theorem spinSimplyConnected_succ (n : ℕ) (hn : 1 < n)
    (hE : Module.finrank ℝ E = n + 1)
    (hLower : ∀ p : U E, SimplyConnectedSpace (S (W p))) : SimplyConnectedSpace (S E) := by
  let : Fact (Module.finrank ℝ E = n + 1) := ⟨hE⟩
  let p := unitOfPositiveFinrank (E := E) (by omega)
  have hW : Module.finrank ℝ (W p) = n := finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere p)
  let w := unitOfPositiveFinrank (E := W p) (by omega)
  let : SimplyConnectedSpace (S (W p)) := hLower p
  let : SimplyConnectedSpace (MulAction.stabilizer (S E) p) :=
    (euclideanSpinStabilizerHomeomorph p w).toHomotopyEquiv.simplyConnectedSpace_iff.mp inferInstance
  have hChart (b : Bool) : spinOrbitChart p b = (stereographic' n (if b then p else -p)).source :=
    (stereographic'_source _).symm
  have hOverlap : IsPathConnected (spinOrbitChart p false ∩ spinOrbitChart p true) := by
    rw [hChart, hChart, inter_comm]
    exact stereographic_antipode_overlap_pathConnected p hn
  obtain ⟨o, ho⟩ := hOverlap.nonempty
  refine simplyConnectedSpace_of_orbitChartCover p (spinOrbitChart p) ?_ ?_ ?_ ?_ o
    (fun b => by cases b; exact ho.1; exact ho.2) (spinOrbitChartSection p w)
    (spinOrbitChartSection_smul p w)
  · intro b
    rw [hChart]
    exact (stereographic' n _).open_source
  · intro y
    by_cases hy : y = p
    · exact ⟨false, hy.symm ▸ ne_neg_of_mem_unit_sphere ℝ p⟩
    · exact ⟨true, hy⟩
  · intro b
    rw [hChart]
    exact stereographic_source_simplyConnected _
  · intro b b'
    cases b <;> cases b'
    · rw [inter_self, hChart]
      exact (stereographic_source_simplyConnected _).isPathConnected
    · exact hOverlap
    · rwa [inter_comm]
    · rw [inter_self, hChart]
      exact (stereographic_source_simplyConnected _).isPathConnected

set_option maxHeartbeats 2000000 in
/-- Euclidean Spin is simply connected in all dimensions at least three. -/
theorem euclideanSpin_simplyConnectedSpace (hE : 3 ≤ Module.finrank ℝ E) :
    SimplyConnectedSpace (S E) := by
  have hAll (n : ℕ) (hn : 3 ≤ n) :
      ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
        Module.finrank ℝ V = n → SimplyConnectedSpace (S V) := by
    induction n, hn using Nat.le_induction with
    | base =>
      intro V _ _ _ hV
      exact euclideanSpinThree_simplyConnectedSpace hV
    | succ n hn ih =>
      intro V _ _ _ hV
      let : Fact (Module.finrank ℝ V = n + 1) := ⟨hV⟩
      apply spinSimplyConnected_succ n (by omega) hV
      intro p
      exact ih (W p) (finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere p))
  exact hAll _ hE E rfl

end

end Uniruledness.AbelianCover
