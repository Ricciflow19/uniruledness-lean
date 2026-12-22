import Uniruledness.AbelianCover.RelativeEmbeddingIntoCompactManifold
import Mathlib.Topology.Homotopy.Path

/-! Extend prescribed end collars to a continuous band by tapering
their widths and inserting a given connecting path. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped unitInterval

noncomputable section

abbrev BandPlane := EuclideanSpace ℝ (Fin 2)

/-- The longitudinal and transverse coordinates of the band. -/
def bandCoordinates : BandPlane ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.piFinTwo ℝ (fun _ => ℝ))

/-- Reduce the width of the initial collar to zero at one third. -/
def bandInitialTaper (z : BandPlane) : BandPlane :=
  bandCoordinates.symm ((bandCoordinates z).1,
    max 0 (min 1 (2 - 6 * (bandCoordinates z).1)) * (bandCoordinates z).2)

/-- Increase the width of the terminal collar from zero at two thirds. -/
def bandTerminalTaper (z : BandPlane) : BandPlane :=
  bandCoordinates.symm ((bandCoordinates z).1,
    max 0 (min 1 (6 * (bandCoordinates z).1 - 4)) * (bandCoordinates z).2)

theorem bandInitialTaper_eq_self (z : BandPlane) (hz : (bandCoordinates z).1 ≤ 1 / 6) :
    bandInitialTaper z = z := by
  have h : 1 ≤ 2 - 6 * (bandCoordinates z).1 := by linarith
  unfold bandInitialTaper
  rw [min_eq_left h, max_eq_right zero_le_one, one_mul]
  exact bandCoordinates.symm_apply_apply z

theorem bandTerminalTaper_eq_self (z : BandPlane) (hz : 5 / 6 ≤ (bandCoordinates z).1) :
    bandTerminalTaper z = z := by
  have h : 1 ≤ 6 * (bandCoordinates z).1 - 4 := by linarith
  unfold bandTerminalTaper
  rw [min_eq_left h, max_eq_right zero_le_one, one_mul]
  exact bandCoordinates.symm_apply_apply z

variable {M : Type*} [TopologicalSpace M]

/-- A connector extends to a continuous rectangle with the
given end collars. In its middle third it is the connector,
constant in the transverse coordinate. -/
theorem exists_continuous_band_with_tapered_end_collars
    (left right : C(BandPlane, M)) {x y : M} (p : Path x y)
    (hx : left (bandCoordinates.symm (1 / 3, 0)) = x)
    (hy : right (bandCoordinates.symm (2 / 3, 0)) = y) :
    ∃ f : C(BandPlane, M),
      (∀ z, (bandCoordinates z).1 ≤ 1 / 3 → f z = left (bandInitialTaper z)) ∧
      (∀ z, 2 / 3 ≤ (bandCoordinates z).1 → f z = right (bandTerminalTaper z)) ∧
      ∀ z, (bandCoordinates z).1 ∈ Icc (1 / 3) (2 / 3) →
        f z = p (projIcc 0 1 zero_le_one (3 * (bandCoordinates z).1 - 1)) := by
  classical
  let t (z : BandPlane) := (bandCoordinates z).1
  let w (z : BandPlane) := (bandCoordinates z).2
  let L (z : BandPlane) :=
    left (bandCoordinates.symm (t z, max 0 (min 1 (2 - 6 * t z)) * w z))
  let R (z : BandPlane) :=
    right (bandCoordinates.symm (t z, max 0 (min 1 (6 * t z - 4)) * w z))
  let C (z : BandPlane) := p (projIcc 0 1 zero_le_one (3 * t z - 1))
  have ht : Continuous t := bandCoordinates.continuous.fst
  have hw : Continuous w := bandCoordinates.continuous.snd
  have hL : Continuous L := left.continuous.comp (bandCoordinates.symm.continuous.comp
    (ht.prodMk (((continuous_const.max
      (continuous_const.min (continuous_const.sub (continuous_const.mul ht)))).mul hw))))
  have hR : Continuous R := right.continuous.comp (bandCoordinates.symm.continuous.comp
    (ht.prodMk (((continuous_const.max
      (continuous_const.min ((continuous_const.mul ht).sub continuous_const))).mul hw))))
  have hC : Continuous C := p.continuous.comp
    ((continuous_projIcc (h := zero_le_one)).comp ((continuous_const.mul ht).sub continuous_const))
  have hLC (z : BandPlane) (hz : t z = 1 / 3) : L z = C z := by
    have hz0 : 3 * t z - 1 = 0 := by rw [hz]; norm_num
    have hh : 2 - 6 * t z = 0 := by rw [hz]; norm_num
    have hLz : L z = x := by
      dsimp only [L]
      rw [hh, min_eq_right zero_le_one, max_self, zero_mul, hz, hx]
    have hCz : C z = x := by
      change p (projIcc 0 1 zero_le_one (3 * t z - 1)) = x
      rw [hz0]
      exact (congrArg p (projIcc_val zero_le_one (0 : I))).trans p.source
    exact hLz.trans hCz.symm
  have hCR (z : BandPlane) (hz : t z = 2 / 3) : C z = R z := by
    have hz1 : 3 * t z - 1 = 1 := by rw [hz]; norm_num
    have hh : 6 * t z - 4 = 0 := by rw [hz]; norm_num
    have hRz : R z = y := by
      dsimp only [R]
      rw [hh, min_eq_right zero_le_one, max_self, zero_mul, hz, hy]
    have hCz : C z = y := by
      change p (projIcc 0 1 zero_le_one (3 * t z - 1)) = y
      rw [hz1]
      exact (congrArg p (projIcc_val zero_le_one (1 : I))).trans p.target
    exact hCz.trans hRz.symm
  let F (z : BandPlane) := if t z ≤ 1 / 3 then L z else C z
  have hF : Continuous F := continuous_if_le ht continuous_const hL.continuousOn hC.continuousOn hLC
  let G (z : BandPlane) := if t z ≤ 2 / 3 then F z else R z
  have hG : Continuous G := by
    apply continuous_if_le ht continuous_const hF.continuousOn hR.continuousOn
    intro z hz
    have hn : ¬ t z ≤ 1 / 3 := by linarith
    exact (ite_eq_right hn).trans (hCR z hz)
  refine ⟨⟨G, hG⟩, ?_, ?_, ?_⟩
  · intro z hz
    have h₂ : t z ≤ 2 / 3 := (show t z ≤ 1 / 3 from hz).trans (by norm_num)
    exact (ite_eq_left h₂).trans (ite_eq_left hz)
  · intro z hz
    change 2 / 3 ≤ t z at hz
    change G z = R z
    rcases hz.eq_or_lt with h | h
    · have hn : ¬ t z ≤ 1 / 3 := by linarith
      exact (ite_eq_left h.ge).trans ((ite_eq_right hn).trans (hCR z h.symm))
    · exact ite_eq_right (not_le.mpr h)
  · intro z hz
    change G z = C z
    rw [show G z = F z from ite_eq_left hz.2]
    rcases hz.1.eq_or_lt with h | h
    · exact (ite_eq_left h.ge).trans (hLC z h.symm)
    · exact ite_eq_right (not_le.mpr h)

/-- A connector extends to a continuous rectangle with the
given end collars. In its middle third it is the connector,
constant in the transverse coordinate. -/
theorem exists_continuous_band_with_end_collars
    (left right : C(BandPlane, M)) {x y : M} (p : Path x y)
    (hx : left (bandCoordinates.symm (1 / 3, 0)) = x)
    (hy : right (bandCoordinates.symm (2 / 3, 0)) = y) :
    ∃ f : C(BandPlane, M),
      (∀ z, (bandCoordinates z).1 ≤ 1 / 6 → f z = left z) ∧
      (∀ z, 5 / 6 ≤ (bandCoordinates z).1 → f z = right z) ∧
      ∀ z, (bandCoordinates z).1 ∈ Icc (1 / 3) (2 / 3) →
        f z = p (projIcc 0 1 zero_le_one (3 * (bandCoordinates z).1 - 1)) := by
  obtain ⟨f, hL, hR, hM⟩ := exists_continuous_band_with_tapered_end_collars left right p hx hy
  refine ⟨f, ?_, ?_, hM⟩
  · intro z hz
    rw [hL z (hz.trans (by norm_num)), bandInitialTaper_eq_self z hz]
  · intro z hz
    rw [hR z ((by norm_num : (2 : ℝ) / 3 ≤ 5 / 6).trans hz), bandTerminalTaper_eq_self z hz]

end

end Uniruledness.AbelianCover
