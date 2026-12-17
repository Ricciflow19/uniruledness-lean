import Uniruledness.AbelianCover.ProperCylindricalEndHeight
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Reparametrize a positive half-space collar interval by an
infinite cylindrical end, with the boundary at infinite time. -/

namespace Uniruledness.AbelianCover

open Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev R := 𝓘(ℝ, ℝ)
private abbrev H := 𝓡∂ 1
private abbrev E := EuclideanSpace ℝ (Fin 1)
private abbrev HalfLine := EuclideanHalfSpace 1
private abbrev Pos : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩

/-- The positive collar times less than the chosen radius. -/
def positiveHalfCollarInterval (r : ℝ) : Opens HalfLine :=
  ⟨{u | 0 < u.val 0 ∧ u.val 0 < r}, by
    have h : Continuous (fun u : HalfLine => u.val 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp continuous_subtype_val
    exact (isOpen_lt (continuous_const (y := 0)) h).inter (isOpen_lt h (continuous_const (y := r)))⟩

private def collarExpVector (r t : ℝ) : E := EuclideanSpace.single 0 (r * Real.exp (-t))

private theorem collarExpVector_zero (r t : ℝ) :
    collarExpVector r t 0 = r * Real.exp (-t) := by simp [collarExpVector]

private theorem contDiff_collarExpVector (r : ℝ) : ContDiff ℝ ∞ (collarExpVector r) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  have hExp : ContDiff ℝ ∞ (fun t : ℝ => r * Real.exp (-t)) :=
    contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)
  have hEq : collarExpVector r = L ∘ (fun t => r * Real.exp (-t)) := by
    funext t
    ext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simp [L, collarExpVector]
  rw [hEq]
  exact L.contDiff.comp hExp

private theorem contMDiff_halfLineCoordinate :
    ContMDiff H R ∞ (fun x : HalfLine => x.val 0) := by
  let L : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  exact L.contDiff.contMDiff.comp H.contMDiff

/-- The time (t>0) corresponds to the collar coordinate
(r\exp(-t)) in ((0,r)). -/
def cylindricalCollarTimeDiffeomorph (r : ℝ) (hr : 0 < r) :
    Pos ≃ₘ^∞⟮R, H⟯ positiveHalfCollarInterval r := by
  let V := positiveHalfCollarInterval r
  let f₀ (t : Pos) : HalfLine :=
    ⟨collarExpVector r t.val, by
      rw [collarExpVector_zero]
      exact (mul_pos hr (Real.exp_pos _)).le⟩
  have hf₀ (t : Pos) : f₀ t ∈ V := by
    change 0 < collarExpVector r t.val 0 ∧ collarExpVector r t.val 0 < r
    rw [collarExpVector_zero]
    refine ⟨mul_pos hr (Real.exp_pos _), ?_⟩
    exact mul_lt_of_lt_one_right hr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos t.property))
  let g₀ (x : V) : ℝ := Real.log r - Real.log (x.val.val 0)
  have hg₀ (x : V) : g₀ x ∈ Pos := by
    have hx : 0 < x.val.val 0 ∧ x.val.val 0 < r := x.property
    exact sub_pos.mpr (Real.log_lt_log hx.1 hx.2)
  refine
    { toFun := fun t => ⟨f₀ t, hf₀ t⟩
      invFun := fun x => ⟨g₀ x, hg₀ x⟩
      left_inv := ?_
      right_inv := ?_
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · intro t
    apply Subtype.ext
    change Real.log r - Real.log (collarExpVector r t.val 0) = t.val
    rw [collarExpVector_zero, Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    ext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    change collarExpVector r (g₀ x) 0 = x.val.val 0
    rw [collarExpVector_zero]
    change r * Real.exp (-(Real.log r - Real.log (x.val.val 0))) = x.val.val 0
    have hx : 0 < x.val.val 0 ∧ x.val.val 0 < r := x.property
    rw [neg_sub, Real.exp_sub, Real.exp_log hx.1, Real.exp_log hr]
    field_simp
  · apply (ContMDiff.subtypeVal_comp_iff V _).mp
    have hComp : ContMDiff R 𝓘(ℝ, E) ∞ (fun t : Pos => collarExpVector r t.val) :=
      (contDiff_collarExpVector r).contMDiff.comp contMDiff_subtype_val
    have hEq : f₀ = H.symm ∘ fun t : Pos => collarExpVector r t.val := by
      funext t
      exact (H.left_inv (f₀ t)).symm
    change ContMDiff R H ∞ f₀
    rw [hEq]
    exact H.contMDiffOn_symm.comp_contMDiff hComp (fun t => mem_range_self (f₀ t))
  · apply (ContMDiff.subtypeVal_comp_iff Pos _).mp
    change ContMDiff H R ∞ g₀
    intro x
    have hC := (contMDiff_halfLineCoordinate.comp
      (contMDiff_subtype_val (U := V))).contMDiffAt (x := x)
    have hx : 0 < x.val.val 0 ∧ x.val.val 0 < r := x.property
    exact contMDiffAt_const.sub ((Real.contDiffAt_log.mpr hx.1.ne').contMDiffAt.comp x hC)

theorem cylindricalCollarTimeDiffeomorph_coordinate (r : ℝ) (hr : 0 < r) (t : Pos) :
    (cylindricalCollarTimeDiffeomorph r hr t).val.val 0 = r * Real.exp (-t.val) :=
  collarExpVector_zero r t.val

end

end Uniruledness.AbelianCover
