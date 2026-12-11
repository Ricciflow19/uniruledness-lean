import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Connectedness of a dense subset from local path connectedness
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology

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

/-- The same density argument applies inside any path-connected open
set when the punctured neighborhoods form a local basis. -/
theorem isPathConnected_inter_of_dense_of_local_basis {X : Type*} [TopologicalSpace X]
    (D : Set X) (hDense : Dense D)
    (hBasis : ∀ x : X, ∀ O : Set X, IsOpen O → x ∈ O →
      ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ O ∧ IsPathConnected (D ∩ W))
    {U : Set X} (hU : IsOpen U) (hConn : IsPathConnected U) : IsPathConnected (D ∩ U) := by
  let T : Set U := (Subtype.val : U → X) ⁻¹' D
  have hDenseT : Dense T := hDense.preimage hU.isOpenEmbedding_subtypeVal.isOpenMap
  letI : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp hConn
  have hLocal (x : U) : ∃ W : Set U, IsOpen W ∧ x ∈ W ∧ IsPathConnected (T ∩ W) := by
    obtain ⟨W, hW, hx, hWU, hWC⟩ := hBasis x.val U hU x.property
    let S : Set U := (Subtype.val : U → X) ⁻¹' W
    have hImage : (Subtype.val : U → X) '' (T ∩ S) = D ∩ W := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hy
        exact ⟨⟨y, hWU hy.2⟩, hy, rfl⟩
    refine ⟨S, hW.preimage continuous_subtype_val, hx, ?_⟩
    rwa [IsInducing.subtypeVal.isPathConnected_iff, hImage]
  have hT := isPathConnected_of_dense_of_local_intersections T hDenseT hLocal
  have hImage : (Subtype.val : U → X) '' T = D ∩ U := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu, u.property⟩
    · intro hx
      exact ⟨⟨x, hx.2⟩, hx.1, rfl⟩
  exact hImage ▸ hT.image continuous_subtype_val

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

/-- A complex coordinate ball with coordinate hyperplanes through its
center removed is a product of disks and punctured disks. -/
theorem complexBall_avoiding_coordinateHyperplanes_isPathConnected {I : Type*}
    [Fintype I] [DecidableEq I] (B : Finset I) (z : I → ℂ) {r : ℝ} (hr : 0 < r)
    (hCenter : ∀ j ∈ B, z j = 0) :
    IsPathConnected (Metric.ball z r ∩ {v : I → ℂ | ∀ j ∈ B, v j ≠ 0}) := by
  let P (j : I) : Set ℂ := if j ∈ B then Metric.ball 0 r \ {0} else Metric.ball (z j) r
  have hPi : Metric.ball z r ∩ {v : I → ℂ | ∀ j ∈ B, v j ≠ 0} = univ.pi P := by
    ext v
    simp only [ball_pi z hr, mem_inter_iff, mem_univ_pi, mem_setOf_eq]
    constructor
    · intro ⟨hW, hK⟩ j
      by_cases hj : j ∈ B
      · have hw := hW j
        rw [hCenter j hj] at hw
        simp only [P, if_pos hj, mem_diff, mem_singleton_iff]
        exact ⟨hw, hK j hj⟩
      · simpa only [P, if_neg hj] using hW j
    · intro h
      constructor
      · intro j
        by_cases hj : j ∈ B
        · rw [hCenter j hj]
          have hj' : v j ∈ Metric.ball (0 : ℂ) r \ {0} := by simpa only [P, if_pos hj] using h j
          exact hj'.1
        · simpa only [P, if_neg hj] using h j
      · intro j hj
        have hj' : v j ∈ Metric.ball (0 : ℂ) r \ {0} := by simpa only [P, if_pos hj] using h j
        exact hj'.2
  rw [hPi]
  apply IsPathConnected.pi
  intro j
  by_cases hj : j ∈ B
  · simpa only [P, if_pos hj] using complexPuncturedBall_isPathConnected hr
  · simpa only [P, if_neg hj] using
      ((convex_ball (z j) r).isPathConnected ⟨z j, Metric.mem_ball_self hr⟩)

end Uniruledness.AbelianCover
