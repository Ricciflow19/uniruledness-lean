import Uniruledness.AbelianCover.QuadraticMorseCollarPath
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The radial coordinate of a circle-surgery trace agrees with
ordinary disk radii on its two boundary levels. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

/-- Change from a logarithmic normal radius to total squared radius,
keeping the height coordinate fixed. -/
def morseTraceLogRadiusChange (τ : ℝ) :
    PartialDiffeomorph (J (ℝ × ℝ)) (J (ℝ × ℝ)) (ℝ × ℝ) (ℝ × ℝ) ∞ where
  toFun x := (x.1, τ + 2 * Real.exp x.2 ^ 2)
  invFun y := (y.1, Real.log ((y.2 - τ) / 2) / 2)
  source := univ
  target := {y | τ < y.2}
  map_source' x _ := by
    change τ < τ + 2 * Real.exp x.2 ^ 2
    nlinarith [sq_pos_of_pos (Real.exp_pos x.2)]
  map_target' _ _ := mem_univ _
  left_inv' x _ := by
    refine Prod.ext rfl ?_
    have he : (τ + 2 * Real.exp x.2 ^ 2 - τ) / 2 = Real.exp x.2 ^ 2 := by ring
    change Real.log ((τ + 2 * Real.exp x.2 ^ 2 - τ) / 2) / 2 = x.2
    rw [he, pow_two, ← Real.exp_add, Real.log_exp]
    ring
  right_inv' y hy := by
    refine Prod.ext rfl ?_
    change τ + 2 * Real.exp (Real.log ((y.2 - τ) / 2) / 2) ^ 2 = y.2
    rw [pow_two, ← Real.exp_add, show
      Real.log ((y.2 - τ) / 2) / 2 + Real.log ((y.2 - τ) / 2) / 2 =
        Real.log ((y.2 - τ) / 2) by ring, Real.exp_log (half_pos (sub_pos.mpr hy))]
    ring
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const continuous_snd
  contMDiffOn_toFun := by
    have hExp : ContDiff ℝ ∞ (fun x : ℝ × ℝ => Real.exp x.2 ^ 2) :=
      (Real.contDiff_exp.comp contDiff_snd).pow _
    exact (contDiff_fst.prodMk (contDiff_const.add (contDiff_const.mul hExp))).contMDiff.contMDiffOn
  contMDiffOn_invFun := by
    apply ContDiffOn.contMDiffOn
    refine contDiffOn_fst.prodMk ?_
    have hLog : ContDiffOn ℝ ∞ Real.log (Ioi 0) :=
      fun x h => (Real.contDiffAt_log.mpr (ne_of_gt (show 0 < x from h))).contDiffWithinAt
    exact (hLog.comp ((contDiff_snd.sub contDiff_const).div_const 2).contDiffOn
      (fun y hy => show 0 < (y.2 - τ) / 2 from half_pos (sub_pos.mpr hy))).div_const 2

/-- Restrict the planar height and radius coordinates to a trace
collar which lies off both Morse axes. -/
theorem morseTraceLogRadiusChange_leads_to_regularBand {τ a b l u : ℝ}
    (ha : 0 < a) (hl : - (τ + 2 * a ^ 2) ≤ l) (hu : u ≤ τ + 2 * a ^ 2) :
    MapsTo (morseTraceLogRadiusChange τ) (Ioo l u ×ˢ Ioo (Real.log a) (Real.log b)) quadraticMorseRadialBand := by
  intro w hw
  have hR : a < Real.exp w.2 := (Real.log_lt_iff_lt_exp ha).mp hw.2.1
  have hSq : a ^ 2 < Real.exp w.2 ^ 2 := (sq_lt_sq₀ ha.le (Real.exp_pos w.2).le).mpr hR
  have hh : |w.1| < τ + 2 * a ^ 2 := abs_lt.mpr ⟨hl.trans_lt hw.1.1, hw.1.2.trans_le hu⟩
  exact hh.trans (by change τ + 2 * a ^ 2 < τ + 2 * Real.exp w.2 ^ 2; linarith)

/-- An open rectangular strip in the height and radial coordinates. -/
abbrev morseTraceRadialStrip (l u a b : ℝ) : Opens (ℝ × ℝ) :=
  ⟨Ioo l u ×ˢ Ioo a b, isOpen_Ioo.prod isOpen_Ioo⟩

private theorem morseTraceLogRadiusChange_mem_strip_iff {τ a b l u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (x : ℝ × ℝ) :
    morseTraceLogRadiusChange τ x ∈ morseTraceRadialStrip l u (τ + 2 * a ^ 2) (τ + 2 * b ^ 2) ↔
    x ∈ morseTraceRadialStrip l u (Real.log a) (Real.log b) := by
  have hExp := Real.exp_pos x.2
  change (x.1 ∈ Ioo l u ∧ τ + 2 * Real.exp x.2 ^ 2 ∈ Ioo (τ + 2 * a ^ 2) (τ + 2 * b ^ 2)) ↔ _
  refine and_congr_right fun _ => ?_
  change (τ + 2 * a ^ 2 < τ + 2 * Real.exp x.2 ^ 2 ∧ τ + 2 * Real.exp x.2 ^ 2 < τ + 2 * b ^ 2) ↔
    (Real.log a < x.2 ∧ x.2 < Real.log b)
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨(Real.log_lt_iff_lt_exp ha).mpr ((sq_lt_sq₀ ha.le hExp.le).mp (by linarith)),
      (Real.lt_log_iff_exp_lt hb).mpr ((sq_lt_sq₀ hExp.le hb.le).mp (by linarith))⟩
  · rintro ⟨h₁, h₂⟩
    have h₁' := (sq_lt_sq₀ ha.le hExp.le).mpr ((Real.log_lt_iff_lt_exp ha).mp h₁)
    have h₂' := (sq_lt_sq₀ hExp.le hb.le).mpr ((Real.lt_log_iff_exp_lt hb).mp h₂)
    exact ⟨by linarith, by linarith⟩

set_option maxHeartbeats 5300000 in
/-- The logarithmic and squared radial strips give the same smooth
coordinates, preserving the height. -/
def morseTraceRadialStripDiffeomorph (τ l u : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    morseTraceRadialStrip l u (Real.log a) (Real.log b) ≃ₘ^∞⟮J (ℝ × ℝ), J (ℝ × ℝ)⟯
      morseTraceRadialStrip l u (τ + 2 * a ^ 2) (τ + 2 * b ^ 2) := by
  let U := morseTraceRadialStrip l u (Real.log a) (Real.log b)
  let V := morseTraceRadialStrip l u (τ + 2 * a ^ 2) (τ + 2 * b ^ 2)
  let T := morseTraceLogRadiusChange τ
  have hM (x : ℝ × ℝ) := morseTraceLogRadiusChange_mem_strip_iff (τ := τ) (l := l) (u := u)
    ha (ha.trans hab) x
  have hT (z : V) : z.val ∈ T.target := by
    change τ < z.val.2
    have hz : τ + 2 * a ^ 2 < z.val.2 := z.property.2.1
    linarith [sq_pos_of_pos ha]
  let F (x : U) : V := ⟨T x.val, (hM x.val).mpr x.property⟩
  let G (z : V) : U := ⟨T.symm z.val, (hM _).mp (by
    change T (T.symm z.val) ∈ V
    have hz : T.toPartialEquiv (T.symm.toPartialEquiv z.val) = z.val := T.right_inv (hT z)
    rw [hz]
    exact z.property)⟩
  refine
    { toFun := F
      invFun := G
      left_inv := fun x => Subtype.ext (T.left_inv (mem_univ x.val))
      right_inv := fun z => Subtype.ext (T.right_inv (hT z))
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · exact (ContMDiff.subtypeVal_comp_iff V _).mp
      (T.contMDiffOn_toFun.comp_contMDiff contMDiff_subtype_val (fun _ => mem_univ _))
  · exact (ContMDiff.subtypeVal_comp_iff U _).mp
      (T.contMDiffOn_invFun.comp_contMDiff contMDiff_subtype_val hT)

end

end Uniruledness.AbelianCover
