import Uniruledness.AbelianCover.SmoothPolarCoordinates
import Mathlib.Topology.Homotopy.Path

/-! Insert a circle homotopy between two prescribed collars in a planar
annulus. The inner and outer boundary circles lie in the collar regions. -/

namespace Uniruledness.AbelianCover

open Metric Set Topology
open scoped Topology unitInterval

noncomputable section

local instance circleHomotopyAnnulusDim : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

variable {M : Type*} [TopologicalSpace M]

/-- Extend a circle homotopy across the middle of an annulus,
with prescribed collar maps near the two boundary components. -/
theorem exists_collared_circle_homotopy_annulus
    {f₀ f₁ : C(Circle, M)} (H : f₀.Homotopy f₁) (p : Circle)
    (left right : ℝ × Circle → M)
    (hL : ContinuousOn left (Ioo (1 / 2 : ℝ) (9 / 2) ×ˢ univ))
    (hR : ContinuousOn right (Ioo (1 / 2 : ℝ) (9 / 2) ×ˢ univ))
    (hL₂ : ∀ z, left (2, z) = f₀ z) (hR₃ : ∀ z, right (3, z) = f₁ z) :
    let U := {z : ℂ | ‖z‖ ∈ Ioo (1 / 2 : ℝ) (9 / 2)}
    ∃ f : ℂ → M, ContinuousOn f U ∧
      (∀ z, ‖z‖ ≤ 2 → f z = left (polarCoordinates p z)) ∧
      (∀ z, 3 ≤ ‖z‖ → f z = right (polarCoordinates p z)) ∧
      ∀ z, ‖z‖ ∈ Icc (2 : ℝ) 3 →
        f z = H (projIcc 0 1 zero_le_one (‖z‖ - 2), sphereNormalize p z) := by
  classical
  intro U
  let v (z : ℂ) := ‖z‖
  let L (z : ℂ) := left (polarCoordinates p z)
  let R (z : ℂ) := right (polarCoordinates p z)
  let C (z : ℂ) := H (projIcc 0 1 zero_le_one (v z - 2), sphereNormalize p z)
  let G (z : ℂ) := if v z ≤ 2 then L z else C z
  let f (z : ℂ) := if v z ≤ 3 then G z else R z
  have hNZ (z : U) : z.val ≠ 0 := norm_ne_zero_iff.mp (lt_trans (by norm_num) z.property.1).ne'
  have hS : Continuous (fun z : U => sphereNormalize p z.val) :=
    sphereNormalize_continuous_comp p continuous_subtype_val hNZ
  have hNorm : Continuous (fun z : U => v z.val) := continuous_subtype_val.norm
  have hPolar : Continuous (fun z : U => polarCoordinates p z.val) := hNorm.prodMk hS
  have hMap (z : U) : polarCoordinates p z.val ∈ Ioo (1 / 2 : ℝ) (9 / 2) ×ˢ univ :=
    ⟨z.property, mem_univ _⟩
  have hL' : Continuous (fun z : U => L z.val) := hL.comp_continuous hPolar hMap
  have hR' : Continuous (fun z : U => R z.val) := hR.comp_continuous hPolar hMap
  have hC' : Continuous (fun z : U => C z.val) := H.continuous.comp
    (((continuous_projIcc (h := zero_le_one)).comp (hNorm.sub continuous_const)).prodMk hS)
  have hLC (z : ℂ) (hz : v z = 2) : L z = C z := by
    let w : Circle := sphereNormalize (E := ℂ) p z
    change left (v z, w) = H (projIcc 0 1 zero_le_one (v z - 2), w)
    rw [hz, sub_self, show projIcc 0 1 zero_le_one 0 = (0 : I) from projIcc_val zero_le_one 0]
    exact (hL₂ w).trans (H.apply_zero w).symm
  have hCR (z : ℂ) (hz : v z = 3) : C z = R z := by
    let w : Circle := sphereNormalize (E := ℂ) p z
    change H (projIcc 0 1 zero_le_one (v z - 2), w) = right (v z, w)
    rw [hz, show (3 : ℝ) - 2 = 1 by norm_num,
      show projIcc 0 1 zero_le_one 1 = (1 : I) from projIcc_val zero_le_one 1]
    exact (H.apply_one w).trans (hR₃ w).symm
  have hG : Continuous (fun z : U => G z.val) :=
    continuous_if_le hNorm continuous_const hL'.continuousOn hC'.continuousOn (fun z => hLC z.val)
  have hf : Continuous (fun z : U => f z.val) := by
    apply continuous_if_le hNorm continuous_const hG.continuousOn hR'.continuousOn
    intro z hz
    have hn : ¬ v z.val ≤ 2 := by linarith
    exact (ite_eq_right hn).trans (hCR z.val hz)
  refine ⟨f, continuousOn_iff_continuous_domRestrict.mpr hf, ?_, ?_, ?_⟩
  · intro z hz
    have h : v z ≤ 3 := (show v z ≤ 2 from hz).trans (by norm_num)
    exact (ite_eq_left h).trans (ite_eq_left hz)
  · intro z hz
    rcases hz.eq_or_lt with h | h
    · have hn : ¬ v z ≤ 2 := by change 3 = v z at h; linarith
      exact (ite_eq_left h.ge).trans ((ite_eq_right hn).trans (hCR z h.symm))
    · exact ite_eq_right (not_le.mpr h)
  · intro z hz
    change f z = C z
    rw [show f z = G z from ite_eq_left hz.2]
    rcases hz.1.eq_or_lt with h | h
    · exact (ite_eq_left h.ge).trans (hLC z h.symm)
    · exact ite_eq_right (not_le.mpr h)

end

end Uniruledness.AbelianCover
