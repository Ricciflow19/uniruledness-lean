import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Uniruledness.AbelianCover.FundamentalGroupProductModels

/-!
# The winding-number coordinate on a punctured complex disk
-/

namespace Uniruledness.AbelianCover

open Set

noncomputable section

abbrev puncturedComplexDisk (r : ℝ) := ↥(Metric.ball (0 : ℂ) r \ {0})

private theorem puncturedComplexDisk_ne_zero {r : ℝ} (z : puncturedComplexDisk r) : z.val ≠ 0 :=
  fun h => z.property.2 (mem_singleton_iff.mpr h)

private theorem puncturedComplexDisk_norm_lt {r : ℝ} (z : puncturedComplexDisk r) : ‖z.val‖ < r := by
  simpa only [Metric.mem_ball, dist_zero_right] using z.property.1

private theorem puncturedComplexDisk_norm_pos {r : ℝ} (z : puncturedComplexDisk r) : 0 < ‖z.val‖ :=
  norm_pos_iff.mpr (puncturedComplexDisk_ne_zero z)

private theorem puncturedComplexDisk_norm_cast_ne_zero {r : ℝ} (z : puncturedComplexDisk r) :
    (‖z.val‖ : ℂ) ≠ 0 := by exact_mod_cast (puncturedComplexDisk_norm_pos z).ne'

private def puncturedComplexDiskDirection {r : ℝ} (z : puncturedComplexDisk r) : Circle :=
  ⟨z.val / (‖z.val‖ : ℂ), by
    change z.val / (‖z.val‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_of_nonneg (norm_nonneg _),
      div_self (puncturedComplexDisk_norm_pos z).ne']⟩

private theorem radius_mul_direction_norm {r : ℝ} (q : Ioo (0 : ℝ) r × Circle) :
    ‖(q.1.val : ℂ) * (q.2 : ℂ)‖ = q.1.val := by
  rw [norm_mul, Complex.norm_of_nonneg q.1.property.1.le, q.2.norm_coe, mul_one]

/-- Polar coordinates identify the punctured disk with an open interval
of radii times the unit circle. -/
def puncturedComplexDiskPolar (r : ℝ) : puncturedComplexDisk r ≃ₜ Ioo (0 : ℝ) r × Circle where
  toFun z := ⟨⟨‖z.val‖, puncturedComplexDisk_norm_pos z, puncturedComplexDisk_norm_lt z⟩,
    puncturedComplexDiskDirection z⟩
  invFun q := ⟨(q.1.val : ℂ) * (q.2 : ℂ), by
    constructor
    · rw [Metric.mem_ball, dist_zero_right, radius_mul_direction_norm]
      exact q.1.property.2
    · intro h
      have h0 := mem_singleton_iff.mp h
      have hNorm := radius_mul_direction_norm q
      rw [h0, norm_zero] at hNorm
      exact q.1.property.1.ne hNorm⟩
  left_inv z := by
    apply Subtype.ext
    change (‖z.val‖ : ℂ) * (z.val / (‖z.val‖ : ℂ)) = z.val
    field_simp [puncturedComplexDisk_norm_cast_ne_zero z]
  right_inv q := by
    apply Prod.ext
    · exact Subtype.ext (radius_mul_direction_norm q)
    · apply Subtype.ext
      change ((q.1.val : ℂ) * (q.2 : ℂ)) / (‖(q.1.val : ℂ) * (q.2 : ℂ)‖ : ℂ) = q.2.val
      rw [radius_mul_direction_norm]
      have h : (q.1.val : ℂ) ≠ 0 := by exact_mod_cast q.1.property.1.ne'
      field_simp [h]
  continuous_toFun :=
    (continuous_subtype_val.norm.subtype_mk _).prodMk
      ((continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
        puncturedComplexDisk_norm_cast_ne_zero).subtype_mk _)
  continuous_invFun :=
    ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- The fundamental group of a punctured complex disk is infinite cyclic. -/
def puncturedComplexDiskFundamentalGroupEquiv {r : ℝ} (z : puncturedComplexDisk r) :
    FundamentalGroup (puncturedComplexDisk r) z ≃* Multiplicative ℤ := by
  let e := puncturedComplexDiskPolar r
  let p := e z
  letI : ContractibleSpace (Ioo (0 : ℝ) r) :=
    (convex_Ioo _ _).contractibleSpace ⟨p.1.val, p.1.property⟩
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let S := FundamentalGroup (Ioo (0 : ℝ) r) p.1
  let C := FundamentalGroup Circle p.2
  let eC : S × C ≃* C := MulEquiv.ofBijective (MonoidHom.snd S C) ⟨
    fun _ _ h => Prod.ext (Subsingleton.elim _ _) h, fun c => ⟨(1, c), rfl⟩⟩
  let h := AddCircle.homeomorphCircle'.symm
  exact (fundamentalGroupHomeomorphEquiv e z).trans ((fundamentalGroupProdEquiv p.1 p.2).trans
    (eC.trans ((fundamentalGroupHomeomorphEquiv h p.2).trans (AddCircle.windingNumberIso (h p.2)))))

end

end Uniruledness.AbelianCover
