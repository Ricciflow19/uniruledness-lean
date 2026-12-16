import Uniruledness.AbelianCover.CubeMapAvoidZero
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.TietzeExtension

/-! A low-dimensional cube can be moved off a point inside
a coordinate ball, keeping its values outside that ball fixed. -/

namespace Uniruledness.AbelianCover

open Function Metric Set
open scoped unitInterval

noncomputable section

private abbrev V (d : ℕ) := Fin d → ℝ
private abbrev Cube (d : ℕ) := Fin d → I

set_option maxHeartbeats 6500000 in
/-- A cube of dimension less than the coordinate dimension
can be deformed off the chart center. The deformation is fixed
at all parameters mapping outside a specified closed disk. -/
theorem exists_cube_homotopy_avoiding_chart_center
    {m n : ℕ} (hmn : m < n) {M : Type} [TopologicalSpace M] [T2Space M]
    (c : OpenPartialHomeomorph M (V n)) {p : M} (hp : p ∈ c.source) (h₀ : c p = 0)
    {r : ℝ} (hr : 0 < r) (hTarget : closedBall (0 : V n) (3 * r) ⊆ c.target)
    (f : C(Cube m, M)) :
    ∃ H : C(I × Cube m, M),
      (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) ≠ p) ∧
      ∀ x, f x ∉ c.symm '' closedBall 0 (2 * r) → ∀ t, H (t, x) = f x := by
  classical
  let D := c.symm '' closedBall (0 : V n) (2 * r)
  let U := c.symm '' ball (0 : V n) (2 * r)
  have hClosed : closedBall (0 : V n) (2 * r) ⊆ c.target :=
    (closedBall_subset_closedBall (by linarith)).trans hTarget
  have hUtarget : ball (0 : V n) (2 * r) ⊆ c.target := ball_subset_closedBall.trans hClosed
  have hD : IsClosed D :=
    ((isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hClosed)).isClosed
  have hU : IsOpen U := by
    rw [show U = c.symm '' (c.target ∩ ball 0 (2 * r)) from
      congrArg (fun A => c.symm '' A) (inter_eq_right.mpr hUtarget).symm]
    exact c.symm.isOpen_image_source_inter isOpen_ball
  have hUD : U ⊆ D := image_mono ball_subset_closedBall
  have hDsrc : D ⊆ c.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact c.map_target (hClosed hy)
  let K := f ⁻¹' D
  have hK : IsClosed K := hD.preimage f.continuous
  let v : C(K, V n) := ⟨fun x => c (f x.val),
    c.continuousOn.comp_continuous (f.continuous.comp continuous_subtype_val)
      (fun x => hDsrc x.property)⟩
  obtain ⟨u, hu⟩ := v.exists_restrict_eq hK
  have hu' (x : Cube m) (hx : x ∈ K) : u x = c (f x) :=
    DFunLike.congr_fun hu ⟨x, hx⟩
  have hInv (x : Cube m) (hx : x ∈ K) : c.symm (u x) = f x := by
    rw [hu' x hx, c.left_inv (hDsrc hx)]
  have hUnorm (x : Cube m) (hx : x ∈ K) : ‖u x‖ ≤ 2 * r := by
    obtain ⟨y, hy, he⟩ := (show f x ∈ D from hx)
    rw [hu' x hx, ← he, c.right_inv (hClosed hy)]
    exact mem_closedBall_zero_iff.mp hy
  obtain ⟨g, hg, hAvoid⟩ := exists_cube_map_close_avoiding_zero hmn u hr
  let β (x : Cube m) : ℝ := min 1 (max 0 ((2 * r - ‖u x‖) / r))
  have hβ : Continuous β := by fun_prop
  have hβ₀ (x : Cube m) : 0 ≤ β x := le_min zero_le_one (le_max_left _ _)
  have hβ₁ (x : Cube m) : β x ≤ 1 := min_le_left _ _
  let η (q : I × Cube m) : ℝ := q.1.val * β q.2
  have hη : Continuous η := (continuous_subtype_val.comp continuous_fst).mul (hβ.comp continuous_snd)
  have hηN (q : I × Cube m) : ‖η q‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg q.1.property.1 (hβ₀ q.2))]
    exact (mul_le_of_le_one_left (hβ₀ q.2) q.1.property.2).trans (hβ₁ q.2)
  let w (q : I × Cube m) : V n := u q.2 + η q • (g q.2 - u q.2)
  have hw : Continuous w :=
    (u.continuous.comp continuous_snd).add (hη.smul ((g.continuous.sub u.continuous).comp continuous_snd))
  have hPert (q : I × Cube m) : ‖η q • (g q.2 - u q.2)‖ < r := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hηN q)).trans_lt (hg q.2)
  let K' : Set (I × Cube m) := Prod.snd ⁻¹' K
  have hK' : IsClosed K' := hK.preimage continuous_snd
  have hInside (q : I × Cube m) (hq : q ∈ K') : w q ∈ c.target := by
    apply hTarget
    apply mem_closedBall_zero_iff.mpr
    exact (norm_add_le _ _).trans (by linarith [hUnorm q.2 hq, hPert q])
  have hEdge (q : I × Cube m) (hq : q ∈ frontier K') : ‖u q.2‖ ≥ 2 * r := by
    have hqK : q ∈ K' := hK'.frontier_subset hq
    by_contra! hn
    have hqU : q ∈ (f ∘ Prod.snd) ⁻¹' U :=
      ⟨u q.2, mem_ball_zero_iff.mpr hn, hInv q.2 hqK⟩
    have hs : (f ∘ Prod.snd) ⁻¹' U ⊆ K' := fun _ h => hUD h
    have hi := interior_maximal hs (hU.preimage (f.continuous.comp continuous_snd)) hqU
    exact hq.2 hi
  let H : I × Cube m → M := K'.piecewise (c.symm ∘ w) (f ∘ Prod.snd)
  have hH : Continuous H := by
    apply continuous_piecewise
    · intro q hq
      have hqK : q ∈ K' := hK'.frontier_subset hq
      have hβq : β q.2 = 0 := by
        have he : (2 * r - ‖u q.2‖) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hEdge q hq)) hr.le
        simp [β, max_eq_left he]
      change c.symm (w q) = f q.2
      simpa [w, η, hβq] using hInv q.2 hqK
    · rw [hK'.closure_eq]
      exact c.continuousOn_symm.comp hw.continuousOn hInside
    · exact (f.continuous.comp continuous_snd).continuousOn
  refine ⟨⟨H, hH⟩, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ K
    · have hx' : ((0 : I), x) ∈ K' := hx
      change H (0, x) = f x
      rw [show H (0, x) = c.symm (w (0, x)) from piecewise_eq_of_mem _ _ _ hx']
      simpa [w, η] using hInv x hx
    · exact piecewise_eq_of_notMem _ _ _ (show ((0 : I), x) ∉ K' from hx)
  · intro x hHit
    by_cases hx : x ∈ K
    · have hx' : ((1 : I), x) ∈ K' := hx
      change H (1, x) = p at hHit
      rw [show H (1, x) = c.symm (w (1, x)) from piecewise_eq_of_mem _ _ _ hx'] at hHit
      have hw₀ : w (1, x) = 0 := by
        have he := congrArg c hHit
        rwa [c.right_inv (hInside (1, x) hx'), h₀] at he
      by_cases hSmall : ‖u x‖ ≤ r
      · have hβx : β x = 1 := by
          have he : 1 ≤ (2 * r - ‖u x‖) / r :=
            (le_div_iff₀ hr).mpr (by linarith)
          exact min_eq_left (he.trans (le_max_right _ _))
        have he : w (1, x) = g x := by simp [w, η, hβx]
        exact hAvoid x (he ▸ hw₀)
      · have hPert' := hPert (1, x)
        have he : η (1, x) • (g x - u x) = -u x := by
          have hw' : u x + η (1, x) • (g x - u x) = 0 := hw₀
          exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hw')
        rw [he, norm_neg] at hPert'
        exact hSmall hPert'.le
    · have hx' : ((1 : I), x) ∉ K' := hx
      have he : H (1, x) = f x := piecewise_eq_of_notMem _ _ _ hx'
      have hpD : p ∈ D := ⟨0, mem_closedBall_self (by positivity), h₀ ▸ c.left_inv hp⟩
      exact hx (show f x ∈ D from (he.symm.trans hHit) ▸ hpD)
  · intro x hx t
    exact piecewise_eq_of_notMem _ _ _ (show (t, x) ∉ K' from hx)

end

end Uniruledness.AbelianCover
