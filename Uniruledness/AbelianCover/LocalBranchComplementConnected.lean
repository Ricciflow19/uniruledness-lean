import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Connected.Clopen

/-!
# Connectedness of a dense subset from local path connectedness
-/

namespace Uniruledness.AbelianCover

open Filter Set

/-- If the dense subset meets suitable open neighborhoods in path-connected
sets, it is path connected in a connected ambient space. -/
theorem isPathConnected_of_dense_of_local_intersections {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] (D : Set X) (hD : Dense D)
    (hLocal : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPathConnected (D ∩ U)) :
    IsPathConnected D := by
  obtain ⟨x, hx⟩ := hD.nonempty
  let P := pathComponentIn D x
  have hxP : x ∈ P := mem_pathComponentIn_self hx
  have hPart (U : Set X) (hU : IsPathConnected (D ∩ U)) (hHit : (U ∩ P).Nonempty) : D ∩ U ⊆ P := by
    obtain ⟨y, hyU, hyP⟩ := hHit
    intro z hz
    change JoinedIn D x z
    have hPath := hU.joinedIn y ⟨pathComponentIn_subset hyP, hyU⟩ z hz
    exact (show JoinedIn D x y from hyP).trans (hPath.mono inter_subset_left)
  have hClosure : IsOpen (closure P) := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    obtain ⟨U, hU, hqU, hConn⟩ := hLocal q
    have hHit := mem_closure_iff.mp hq U hU hqU
    have hSub := hPart U hConn hHit
    apply mem_of_superset (hU.mem_nhds hqU)
    intro z hz
    apply mem_closure_iff.mpr
    intro V hV hzV
    obtain ⟨w, ⟨hwV, hwU⟩, hwD⟩ :=
      hD.inter_open_nonempty (V ∩ U) (hV.inter hU) ⟨z, hzV, hz⟩
    exact ⟨w, hwV, hSub ⟨hwD, hwU⟩⟩
  have hAll : closure P = univ :=
    (show IsClopen (closure P) from ⟨isClosed_closure, hClosure⟩).eq_univ ⟨x, subset_closure hxP⟩
  refine ⟨x, hx, fun z hz => ?_⟩
  obtain ⟨U, hU, hzU, hConn⟩ := hLocal z
  have hzP : z ∈ closure P := hAll.symm ▸ mem_univ _
  exact hPart U hConn (mem_closure_iff.mp hzP U hU hzU) ⟨hz, hzU⟩

/-- The exponential maps a convex left half-plane onto a punctured disk. -/
theorem complexPuncturedBall_isPathConnected {r : ℝ} (hr : 0 < r) :
    IsPathConnected (Metric.ball (0 : ℂ) r \ {0}) := by
  let H : Set ℂ := {z | z.re < Real.log r}
  have hLin : IsLinearMap ℝ Complex.re := by
    constructor
    · intro x y
      exact Complex.add_re x y
    · intro a x
      exact Complex.reCLM.map_smul a x
  have hConv : Convex ℝ H := convex_halfSpace_lt hLin (Real.log r)
  have hNE : H.Nonempty := by
    refine ⟨((Real.log r - 1 : ℝ) : ℂ), ?_⟩
    change (((Real.log r - 1 : ℝ) : ℂ)).re < _
    rw [Complex.ofReal_re]
    exact sub_lt_self _ zero_lt_one
  have hImage : Complex.exp '' H = Metric.ball (0 : ℂ) r \ {0} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      change w.re < Real.log r at hw
      refine ⟨?_, Complex.exp_ne_zero w⟩
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp, ← Real.exp_log hr]
      exact Real.exp_lt_exp.mpr hw
    · rintro ⟨hz, hNZ⟩
      have hz₀ : z ≠ 0 := hNZ
      refine ⟨Complex.log z, ?_, Complex.exp_log hz₀⟩
      rw [Metric.mem_ball, dist_zero_right] at hz
      change (Complex.log z).re < Real.log r
      apply Real.exp_lt_exp.mp
      rwa [← Complex.norm_exp, Complex.exp_log hz₀, Real.exp_log hr]
  rw [← hImage]
  exact (hConv.isPathConnected hNE).image Complex.continuous_exp

end Uniruledness.AbelianCover
