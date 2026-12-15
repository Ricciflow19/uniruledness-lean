import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Order.ProjIcc

/-! In a simply connected space an edge can be contracted to a
common vertex while its endpoints follow independently chosen
paths to that vertex. The two endpoint tracks use the same timing
for every edge. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped unitInterval

noncomputable section

private def clampI (t : ℝ) : I := projIcc 0 1 zero_le_one t

private theorem continuous_clampI : Continuous clampI :=
  continuous_projIcc (h := zero_le_one)

private theorem clampI_val (t : I) : clampI t.val = t :=
  projIcc_val zero_le_one t

private theorem clampI_zero : clampI 0 = 0 := projIcc_left _

private theorem clampI_one : clampI 1 = 1 := projIcc_right _

variable {M : Type*} [TopologicalSpace M] {a b o : M}

/-- Shrink the tails of the two paths to their common endpoint. -/
def pathTailSweep (p : Path a o) (q : Path b o) :
    (p.trans q.symm).toContinuousMap.Homotopy (ContinuousMap.const I o) := by
  let F (z : I × I) : M :=
    if z.2.val ≤ 1 / 2 then p (clampI (z.1.val + (1 - z.1.val) * (2 * z.2.val)))
    else q (clampI (z.1.val + (1 - z.1.val) * (2 * (1 - z.2.val))))
  have hF₀ : Continuous (fun z : I × I => p (clampI (z.1.val + (1 - z.1.val) * (2 * z.2.val)))) :=
    p.continuous.comp (continuous_clampI.comp (by fun_prop))
  have hF₁ : Continuous (fun z : I × I => q (clampI (z.1.val + (1 - z.1.val) * (2 * (1 - z.2.val))))) :=
    q.continuous.comp (continuous_clampI.comp (by fun_prop))
  have hF : Continuous F := hF₀.if_le hF₁ (continuous_subtype_val.comp continuous_snd) continuous_const (by
    intro z hz
    have h0 : z.1.val + (1 - z.1.val) * (2 * z.2.val) = 1 := by rw [hz]; ring
    have h1 : z.1.val + (1 - z.1.val) * (2 * (1 - z.2.val)) = 1 := by rw [hz]; ring
    rw [h0, h1, clampI_one, p.target, q.target])
  refine {
    toFun := F
    continuous_toFun := hF
    map_zero_left := fun s => ?_
    map_one_left := fun s => ?_ }
  · change F (0, s) = (p.trans q.symm) s
    simp [F, Path.trans, clampI]
    split_ifs with h
    · rfl
    · change q (clampI (2 * (1 - s.val))) = q (clampI (1 - (2 * s.val - 1)))
      congr 2
      ring
  · change F (1, s) = o
    simp [F, clampI_one, p.target, q.target]

/-- The left endpoint traces the first tail. -/
theorem pathTailSweep_source (p : Path a o) (q : Path b o) (t : I) :
    pathTailSweep p q (t, 0) = p t := by
  change (if (0 : ℝ) ≤ 1 / 2 then p (clampI (t.val + (1 - t.val) * (2 * 0))) else _) = p t
  rw [ite_eq_left (by norm_num), mul_zero, mul_zero, add_zero, clampI_val]

/-- The right endpoint traces the second tail. -/
theorem pathTailSweep_target (p : Path a o) (q : Path b o) (t : I) :
    pathTailSweep p q (t, 1) = q t := by
  change (if (1 : ℝ) ≤ 1 / 2 then _ else q (clampI (t.val + (1 - t.val) * (2 * (1 - 1))))) = q t
  rw [ite_eq_right (by norm_num), sub_self (1 : ℝ), mul_zero, mul_zero, add_zero, clampI_val]

/-- Start moving the endpoints after half of the homotopy time. -/
def edgeContractionClock (t : I) : I := clampI (2 * t.val - 1)

theorem continuous_edgeContractionClock : Continuous edgeContractionClock :=
  continuous_clampI.comp (by fun_prop)

/-- An edge contraction with prescribed vertex tracks. -/
structure PathEdgeContraction (e : Path a b) (p : Path a o) (q : Path b o) where
  homotopy : e.toContinuousMap.Homotopy (ContinuousMap.const I o)
  left_track : ∀ t, homotopy (t, 0) = p (edgeContractionClock t)
  right_track : ∀ t, homotopy (t, 1) = q (edgeContractionClock t)

/-- A simply connected space supplies a contraction of each edge
with the specified endpoint tracks. -/
def pathEdgeContraction [SimplyConnectedSpace M] (e : Path a b) (p : Path a o) (q : Path b o) :
    PathEdgeContraction e p q := by
  let H := (SimplyConnectedSpace.paths_homotopic e (p.trans q.symm)).some
  let T := pathTailSweep p q
  refine ⟨H.toHomotopy.trans T, ?_, ?_⟩
  · intro t
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with h
    · rw [show edgeContractionClock t = 0 from projIcc_of_le_left zero_le_one (by linarith),
        p.source]
      exact H.source _
    · rw [show edgeContractionClock t =
          ⟨2 * t.val - 1, unitInterval.two_mul_sub_one_mem_iff.mpr ⟨lt_of_not_ge h |>.le, t.property.2⟩⟩
        from clampI_val ⟨_, unitInterval.two_mul_sub_one_mem_iff.mpr ⟨lt_of_not_ge h |>.le, t.property.2⟩⟩]
      exact pathTailSweep_source p q _
  · intro t
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with h
    · rw [show edgeContractionClock t = 0 from projIcc_of_le_left zero_le_one (by linarith),
        q.source]
      exact H.target _
    · rw [show edgeContractionClock t =
          ⟨2 * t.val - 1, unitInterval.two_mul_sub_one_mem_iff.mpr ⟨lt_of_not_ge h |>.le, t.property.2⟩⟩
        from clampI_val ⟨_, unitInterval.two_mul_sub_one_mem_iff.mpr ⟨lt_of_not_ge h |>.le, t.property.2⟩⟩]
      exact pathTailSweep_target p q _

end

end Uniruledness.AbelianCover
