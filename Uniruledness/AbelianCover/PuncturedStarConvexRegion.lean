import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Convex
import Uniruledness.AbelianCover.ProductPathFiberTransport
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Radial deformation of a punctured star-convex complex region
-/

namespace Uniruledness.AbelianCover

open Set unitInterval Path.Homotopic.Quotient

noncomputable section

abbrev puncturedStarRegion (S : Set ℂ) := ↥(S \ {0})

variable {S : Set ℂ}

private theorem puncturedStarRegion_ne_zero (z : puncturedStarRegion S) : z.val ≠ 0 :=
  fun h => z.property.2 (mem_singleton_iff.mpr h)

private theorem puncturedStarRegion_norm_pos (z : puncturedStarRegion S) : 0 < ‖z.val‖ :=
  norm_pos_iff.mpr (puncturedStarRegion_ne_zero z)

/-- Projection to the unit circle from a complex region punctured at zero. -/
def puncturedStarDirection (S : Set ℂ) : C(puncturedStarRegion S, Circle) where
  toFun z := ⟨z.val / (‖z.val‖ : ℂ), by
    change z.val / (‖z.val‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_of_nonneg (norm_nonneg _),
      div_self (puncturedStarRegion_norm_pos z).ne']⟩
  continuous_toFun :=
    (continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
      (fun z => Complex.ofReal_ne_zero.mpr (puncturedStarRegion_norm_pos z).ne')).subtype_mk _

private theorem radialCircleInclusion_mem (ρ : ℝ) (hρ : 0 < ρ)
    (hBall : Metric.closedBall (0 : ℂ) ρ ⊆ S) (z : Circle) :
    (ρ : ℂ) * z.val ∈ S \ {0} := by
  have hNorm : ‖(ρ : ℂ) * z.val‖ = ρ := by rw [norm_mul, Complex.norm_of_nonneg hρ.le, z.norm_coe, mul_one]
  refine ⟨hBall (Metric.mem_closedBall.mpr (by rw [dist_zero_right, hNorm])), fun h => ?_⟩
  have h0 := mem_singleton_iff.mp h
  rw [h0, norm_zero] at hNorm
  exact hρ.ne' hNorm.symm

private def radialCircleInclusion (ρ : ℝ) (hρ : 0 < ρ) (hBall : Metric.closedBall (0 : ℂ) ρ ⊆ S) :
    C(Circle, puncturedStarRegion S) where
  toFun z := ⟨(ρ : ℂ) * z.val, radialCircleInclusion_mem ρ hρ hBall z⟩
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

private def radialCoefficient (ρ : ℝ) (t : I) (z : puncturedStarRegion S) : ℝ :=
  (1 - (t : ℝ)) + (t : ℝ) * (ρ / ‖z.val‖)

private theorem radialCoefficient_pos (ρ : ℝ) (hρ : 0 < ρ) (t : I) (z : puncturedStarRegion S) :
    0 < radialCoefficient ρ t z := by
  have h : 0 < ρ / ‖z.val‖ := div_pos hρ (puncturedStarRegion_norm_pos z)
  rcases eq_or_lt_of_le t.property.1 with ht | ht
  · simp [radialCoefficient, ← ht]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos ht h)

private theorem radialDeformation_mem (hS : StarConvex ℝ (0 : ℂ) S)
    (ρ : ℝ) (hρ : 0 < ρ) (hBall : Metric.closedBall (0 : ℂ) ρ ⊆ S)
    (t : I) (z : puncturedStarRegion S) :
    radialCoefficient ρ t z • z.val ∈ S \ {0} := by
  let a := radialCoefficient ρ t z
  have ha : 0 < a := radialCoefficient_pos ρ hρ t z
  have hNorm : ‖a • z.val‖ = (1 - (t : ℝ)) * ‖z.val‖ + (t : ℝ) * ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    simp only [a, radialCoefficient, add_mul, mul_assoc, div_mul_cancel₀ _ (puncturedStarRegion_norm_pos z).ne']
  refine ⟨?_, fun h => (smul_ne_zero ha.ne' (puncturedStarRegion_ne_zero z)) (mem_singleton_iff.mp h)⟩
  by_cases hz : ‖z.val‖ ≤ ρ
  · apply hBall
    rw [Metric.mem_closedBall, dist_zero_right, hNorm]
    nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hz)]
  · have hDiv : ρ / ‖z.val‖ ≤ 1 := (div_le_iff₀ (puncturedStarRegion_norm_pos z)).mpr
      (by simpa only [one_mul] using (le_of_lt (lt_of_not_ge hz)))
    have hLe : a ≤ 1 := by
      change 1 - (t : ℝ) + (t : ℝ) * (ρ / ‖z.val‖) ≤ 1
      linarith [mul_le_mul_of_nonneg_left hDiv t.property.1]
    simpa only [smul_zero, zero_add] using
      hS z.property.1 (sub_nonneg.mpr hLe) ha.le (sub_add_cancel 1 a)

private def radialDeformation (hS : StarConvex ℝ (0 : ℂ) S)
    (ρ : ℝ) (hρ : 0 < ρ) (hBall : Metric.closedBall (0 : ℂ) ρ ⊆ S) :
    C(I × puncturedStarRegion S, puncturedStarRegion S) where
  toFun q := ⟨radialCoefficient ρ q.1 q.2 • q.2.val, radialDeformation_mem hS ρ hρ hBall q.1 q.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    let v : I × puncturedStarRegion S → ℂ := fun q => q.2.val
    have hv : Continuous v := continuous_subtype_val.comp continuous_snd
    have ht : Continuous (fun q : I × puncturedStarRegion S => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hDiv : Continuous (fun q : I × puncturedStarRegion S => ρ / ‖v q‖) :=
      continuous_const.div hv.norm (fun q => (puncturedStarRegion_norm_pos q.2).ne')
    exact ((continuous_const.sub ht).add (ht.mul hDiv)).smul hv

private theorem radialDeformation_zero (hS : StarConvex ℝ (0 : ℂ) S) (ρ : ℝ) (hρ : 0 < ρ)
    (hBall : Metric.closedBall (0 : ℂ) ρ ⊆ S) (z : puncturedStarRegion S) :
    radialDeformation hS ρ hρ hBall (0, z) = z := by
  apply Subtype.ext
  change radialCoefficient ρ 0 z • z.val = z.val
  simp [radialCoefficient]

private theorem radialDeformation_one (hS : StarConvex ℝ (0 : ℂ) S) (ρ : ℝ) (hρ : 0 < ρ)
    (hBall : Metric.closedBall (0 : ℂ) ρ ⊆ S) (z : puncturedStarRegion S) :
    radialDeformation hS ρ hρ hBall (1, z) = radialCircleInclusion ρ hρ hBall (puncturedStarDirection S z) := by
  apply Subtype.ext
  change radialCoefficient ρ 1 z • z.val = (ρ : ℂ) * (z.val / (‖z.val‖ : ℂ))
  have hCoeff : radialCoefficient ρ 1 z = ρ / ‖z.val‖ := by simp [radialCoefficient]
  rw [hCoeff, Complex.real_smul, Complex.ofReal_div]
  ring

private theorem radialDeformation_fixed (hS : StarConvex ℝ (0 : ℂ) S) (ρ : ℝ) (hρ : 0 < ρ)
    (hBall : Metric.closedBall (0 : ℂ) ρ ⊆ S) (z : puncturedStarRegion S)
    (hz : ‖z.val‖ = ρ) (t : I) : radialDeformation hS ρ hρ hBall (t, z) = z := by
  apply Subtype.ext
  change radialCoefficient ρ t z • z.val = z.val
  rw [show radialCoefficient ρ t z = 1 by simp [radialCoefficient, hz, hρ.ne']]
  exact one_smul _ _

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
/-- The radial deformation to an interior circle fixes any basepoint
on that circle throughout the homotopy. -/
private theorem radialDeformation_based (hS : StarConvex ℝ (0 : ℂ) S) (ρ : ℝ) (hρ : 0 < ρ)
    (hBall : Metric.closedBall (0 : ℂ) ρ ⊆ S) {z : puncturedStarRegion S}
    (hz : ‖z.val‖ = ρ) (p : Path z z) :
    p.Homotopic (((p.map (puncturedStarDirection S).continuous).map
      (radialCircleInclusion ρ hρ hBall).continuous).cast
      ((radialDeformation_fixed hS ρ hρ hBall z hz 1).symm.trans (radialDeformation_one hS ρ hρ hBall z))
      ((radialDeformation_fixed hS ρ hρ hBall z hz 1).symm.trans (radialDeformation_one hS ρ hρ hBall z))) := by
  refine ⟨{
    toFun := fun q => radialDeformation hS ρ hρ hBall (q.1, p q.2)
    continuous_toFun := (radialDeformation hS ρ hρ hBall).continuous.comp
      (continuous_fst.prodMk (p.continuous.comp continuous_snd))
    map_zero_left := fun t => radialDeformation_zero hS ρ hρ hBall (p t)
    map_one_left := fun t => radialDeformation_one hS ρ hρ hBall (p t)
    prop' := ?_ }⟩
  intro t u hu
  rcases hu with hu | hu
  · change u = 0 at hu
    subst u
    change radialDeformation hS ρ hρ hBall (t, p 0) = p 0
    rw [p.source]
    exact radialDeformation_fixed hS ρ hρ hBall z hz t
  · change u = 1 at hu
    subst u
    change radialDeformation hS ρ hρ hBall (t, p 1) = p 1
    rw [p.target]
    exact radialDeformation_fixed hS ρ hρ hBall z hz t

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
private theorem puncturedStarDirection_injective_at_radius (hS : StarConvex ℝ (0 : ℂ) S)
    (ρ : ℝ) (hρ : 0 < ρ) (hBall : Metric.closedBall (0 : ℂ) ρ ⊆ S)
    {z : puncturedStarRegion S} (hz : ‖z.val‖ = ρ) (p q : Path z z)
    (h : (mk p).map (puncturedStarDirection S) = (mk q).map (puncturedStarDirection S)) :
    mk p = mk q := by
  let c := radialCircleInclusion ρ hρ hBall
  let f := puncturedStarDirection S
  have hBase : z = c (f z) :=
    (radialDeformation_fixed hS ρ hρ hBall z hz 1).symm.trans (radialDeformation_one hS ρ hρ hBall z)
  have hPath (u : Path z z) : mk u = (((mk u).map f).map c).cast hBase hBase := by
    rw [← mk_map, ← mk_map, ← mk_cast]
    exact Quotient.sound (radialDeformation_based hS ρ hρ hBall hz u)
  have hp := hPath p
  have hq := hPath q
  exact hp.trans ((congrArg (fun u => (u.map c).cast hBase hBase) h).trans hq.symm)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Winding around the puncture distinguishes based homotopy classes
in any star-convex complex region containing a disk around zero. -/
theorem puncturedStarDirection_fundamentalGroup_injective (hS : StarConvex ℝ (0 : ℂ) S)
    (ρ : ℝ) (hρ : 0 < ρ) (hBall : Metric.closedBall (0 : ℂ) ρ ⊆ S) (z : puncturedStarRegion S) :
    Function.Injective (FundamentalGroup.map (puncturedStarDirection S) z) := by
  let c := radialCircleInclusion ρ hρ hBall
  let f := puncturedStarDirection S
  let y := c (f z)
  let k : Path z y :=
    { toFun := fun t => radialDeformation hS ρ hρ hBall (t, z)
      continuous_toFun := (radialDeformation hS ρ hρ hBall).continuous.comp
        (continuous_id.prodMk continuous_const)
      source' := radialDeformation_zero hS ρ hρ hBall z
      target' := radialDeformation_one hS ρ hρ hBall z }
  have hy : ‖y.val‖ = ρ := by
    change ‖(ρ : ℂ) * (f z).val‖ = ρ
    rw [norm_mul, Complex.norm_of_nonneg hρ.le, (f z).norm_coe, mul_one]
  intro a b h
  obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath a)
  obtain ⟨q, hq⟩ := Quotient.exists_rep (FundamentalGroup.toPath b)
  change mk p = FundamentalGroup.toPath a at hp
  change mk q = FundamentalGroup.toPath b at hq
  have hF : (mk p).map f = (mk q).map f := by
    rw [hp, hq]
    exact congrArg FundamentalGroup.toPath h
  let p' := (k.symm.trans p).trans k
  let q' := (k.symm.trans q).trans k
  have hEq : (mk p').map f = (mk q').map f := by
    simp only [p', q', mk_trans, mk_symm, productPath_map_trans, productPath_map_symm, hF]
  have hY := puncturedStarDirection_injective_at_radius hS ρ hρ hBall hy p' q' hEq
  have hCancel (u : Path z z) :
      ((mk k).trans (mk ((k.symm.trans u).trans k))).trans (mk k).symm = mk u := by
    simp only [mk_trans, mk_symm]
    rw [trans_assoc (mk k), trans_assoc ((mk k).symm.trans (mk u)), trans_symm, trans_refl,
      ← trans_assoc, trans_symm, refl_trans]
  have hZ := (hCancel p).symm.trans
    ((congrArg (fun u => ((mk k).trans u).trans (mk k).symm) hY).trans (hCancel q))
  exact congrArg FundamentalGroup.fromPath (hp.symm.trans (hZ.trans hq))

end

end Uniruledness.AbelianCover
