import Uniruledness.AbelianCover.CircleSurgeryTraceLevelPieces
import Uniruledness.AbelianCover.QuadraticMorseLevelCoordinates

/-! The marked disk and cap parametrizations are smooth and have
smooth inverse coordinates on neighborhoods in the handle. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev HandleModel (n : ℕ) := ℂ × Euc (n + 1)
private abbrev LowerModel (n : ℕ) := (𝓡 1).prod (J (Euc (n + 1)))
private abbrev UpperModel (n : ℕ) := (J ℂ).prod (𝓡 n)

local instance circleTraceLevelCoreDimension : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩
local instance circleTraceLevelNormalDimension (n : ℕ) : Fact (finrank ℝ (Euc (n + 1)) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The marked lower disk parametrization is smooth into the
quadratic handle. -/
theorem circleSurgeryTraceLowerHandleLevel_contMDiff {n : ℕ} {τ l u b : ℝ}
    (hτ : 0 < τ) (hb : 0 < b) (ht : -τ ∈ Ioo l u) :
    ContMDiff (LowerModel n) (J (HandleModel n)) ∞
      (fun x : circleSurgeryTraceLowerDisk n b => (circleSurgeryTraceLowerHandleLevel hτ hb ht x).val) := by
  apply (ContMDiff.subtypeVal_comp_iff (circleSurgeryTraceHandle n l u (τ + 2 * b ^ 2)) _).mp
  have hP : ContMDiff (LowerModel n) (𝓡 1) ∞
      (fun x : circleSurgeryTraceLowerDisk n b => x.val.1) := contMDiff_fst.comp contMDiff_subtype_val
  have hV : ContMDiff (LowerModel n) (J (Euc (n + 1))) ∞
      (fun x : circleSurgeryTraceLowerDisk n b => x.val.2) := contMDiff_snd.comp contMDiff_subtype_val
  have hR : ContMDiff (LowerModel n) (J ℝ) ∞
      (fun x : circleSurgeryTraceLowerDisk n b => Real.sqrt (τ + ‖x.val.2‖ ^ 2)) := by
    intro x
    have h : ContMDiffAt (LowerModel n) (J ℝ) ∞ (fun z : circleSurgeryTraceLowerDisk n b =>
        τ + ‖z.val.2‖ ^ 2) x :=
      (contMDiff_const.add ((contDiff_norm_sq ℝ).contMDiff.comp hV)) x
    exact (Real.contDiffAt_sqrt (add_pos_of_pos_of_nonneg hτ (sq_nonneg _)).ne').contMDiffAt.comp x h
  exact (hR.smul ((contMDiff_coe_sphere (n := 1)).comp hP)).prodMk_space hV

/-- The marked upper cap parametrization is smooth into the
quadratic handle. -/
theorem circleSurgeryTraceUpperHandleLevel_contMDiff {n : ℕ} {τ l u b : ℝ}
    (hτ : 0 < τ) (hb : 0 < b) (ht : τ ∈ Ioo l u) :
    ContMDiff (UpperModel n) (J (HandleModel n)) ∞
      (fun x : circleSurgeryCap n b => (circleSurgeryTraceUpperHandleLevel hτ hb ht x).val) := by
  apply (ContMDiff.subtypeVal_comp_iff (circleSurgeryTraceHandle n l u (τ + 2 * b ^ 2)) _).mp
  have hV : ContMDiff (UpperModel n) (J ℂ) ∞ (fun x : circleSurgeryCap n b => x.val.1) :=
    contMDiff_fst.comp contMDiff_subtype_val
  have hP : ContMDiff (UpperModel n) (𝓡 n) ∞ (fun x : circleSurgeryCap n b => x.val.2) :=
    contMDiff_snd.comp contMDiff_subtype_val
  have hR : ContMDiff (UpperModel n) (J ℝ) ∞
      (fun x : circleSurgeryCap n b => Real.sqrt (τ + ‖x.val.1‖ ^ 2)) := by
    intro x
    have h : ContMDiffAt (UpperModel n) (J ℝ) ∞ (fun z : circleSurgeryCap n b =>
        τ + ‖z.val.1‖ ^ 2) x :=
      (contMDiff_const.add ((contDiff_norm_sq ℝ).contMDiff.comp hV)) x
    exact (Real.contDiffAt_sqrt (add_pos_of_pos_of_nonneg hτ (sq_nonneg _)).ne').contMDiffAt.comp x h
  exact hV.prodMk_space (hR.smul ((contMDiff_coe_sphere (n := n)).comp hP))

set_option maxHeartbeats 9300000 in
/-- The inverse disk coordinates extend over an open part of the
handle containing the whole negative marked level in the handle. -/
theorem exists_circleSurgeryTraceLowerHandleLevel_retraction {n : ℕ} {τ l u b : ℝ}
    (hτ : 0 < τ) (hb : 0 < b) (ht : -τ ∈ Ioo l u) :
    let Y := circleSurgeryTraceHandle n l u (τ + 2 * b ^ 2)
    let D := circleSurgeryTraceLowerHandleLevel (n := n) hτ hb ht
    ∃ (O : Opens Y) (k : O → circleSurgeryTraceLowerDisk n b),
      ContMDiff (J (HandleModel n)) (LowerModel n) ∞ k ∧
      ∃ hO : ∀ z, (D z).val ∈ O, ∀ z, k ⟨(D z).val, hO z⟩ = z := by
  intro Y D
  let O : Opens Y := ⟨{x | x.val ∈ quadraticMorseLowerDomain (E := ℂ) (V := Euc (n + 1)) ∧ ‖x.val.2‖ < b},
    ((quadraticMorseLowerDomain (E := ℂ) (V := Euc (n + 1))).isOpen.preimage continuous_subtype_val).inter
      (isOpen_lt (continuous_snd.comp continuous_subtype_val).norm continuous_const)⟩
  let L := quadraticMorseLowerDomain (E := ℂ) (V := Euc (n + 1))
  let j (x : O) : L := ⟨x.val.val, x.property.1⟩
  let k (x : O) : circleSurgeryTraceLowerDisk n b :=
    ⟨quadraticMorseLowerCoordinates (j x), mem_univ _, mem_ball_zero_iff.mpr x.property.2⟩
  have hJ : ContMDiff (J (HandleModel n)) (J (HandleModel n)) ∞ j := by
    apply (ContMDiff.subtypeVal_comp_iff L _).mp
    change ContMDiff (J (HandleModel n)) (J (HandleModel n)) ∞ (fun x : O => x.val.val)
    exact (contMDiff_subtype_val (U := Y)).comp (contMDiff_subtype_val (U := O))
  have hD (z : circleSurgeryTraceLowerDisk n b) : (D z).val ∈ O :=
    ⟨negativeQuadraticMorseLevel_mem_lowerDomain hτ (negativeQuadraticMorseLevel τ hτ z.val),
      mem_ball_zero_iff.mp z.property.2⟩
  refine ⟨O, k, (ContMDiff.subtypeVal_comp_iff (circleSurgeryTraceLowerDisk n b) _).mp
    ((quadraticMorseLowerCoordinates_contMDiff (m := 1)).comp hJ), hD, ?_⟩
  intro z
  apply Subtype.ext
  change (negativeQuadraticMorseLevel τ hτ).symm (negativeQuadraticMorseLevel τ hτ z.val) = z.val
  exact (negativeQuadraticMorseLevel τ hτ).symm_apply_apply z.val

set_option maxHeartbeats 9300000 in
/-- The inverse cap coordinates extend over an open part of the
handle containing the whole positive marked level in the handle. -/
theorem exists_circleSurgeryTraceUpperHandleLevel_retraction {n : ℕ} {τ l u b : ℝ}
    (hτ : 0 < τ) (hb : 0 < b) (ht : τ ∈ Ioo l u) :
    let Y := circleSurgeryTraceHandle n l u (τ + 2 * b ^ 2)
    let D := circleSurgeryTraceUpperHandleLevel (n := n) hτ hb ht
    ∃ (O : Opens Y) (k : O → circleSurgeryCap n b),
      ContMDiff (J (HandleModel n)) (UpperModel n) ∞ k ∧
      ∃ hO : ∀ z, (D z).val ∈ O, ∀ z, k ⟨(D z).val, hO z⟩ = z := by
  intro Y D
  let O : Opens Y := ⟨{x | x.val ∈ quadraticMorseUpperDomain (E := ℂ) (V := Euc (n + 1)) ∧ ‖x.val.1‖ < b},
    ((quadraticMorseUpperDomain (E := ℂ) (V := Euc (n + 1))).isOpen.preimage continuous_subtype_val).inter
      (isOpen_lt (continuous_fst.comp continuous_subtype_val).norm continuous_const)⟩
  let L := quadraticMorseUpperDomain (E := ℂ) (V := Euc (n + 1))
  let j (x : O) : L := ⟨x.val.val, x.property.1⟩
  let k (x : O) : circleSurgeryCap n b := ⟨quadraticMorseUpperCoordinates (j x), x.property.2⟩
  have hJ : ContMDiff (J (HandleModel n)) (J (HandleModel n)) ∞ j := by
    apply (ContMDiff.subtypeVal_comp_iff L _).mp
    change ContMDiff (J (HandleModel n)) (J (HandleModel n)) ∞ (fun x : O => x.val.val)
    exact (contMDiff_subtype_val (U := Y)).comp (contMDiff_subtype_val (U := O))
  have hD (z : circleSurgeryCap n b) : (D z).val ∈ O :=
    ⟨positiveQuadraticMorseLevel_mem_upperDomain hτ (positiveQuadraticMorseLevel τ hτ z.val), z.property⟩
  refine ⟨O, k, (ContMDiff.subtypeVal_comp_iff (circleSurgeryCap n b) _).mp
    ((quadraticMorseUpperCoordinates_contMDiff (n := n)).comp hJ), hD, ?_⟩
  intro z
  apply Subtype.ext
  change (positiveQuadraticMorseLevel τ hτ).symm (positiveQuadraticMorseLevel τ hτ z.val) = z.val
  exact (positiveQuadraticMorseLevel τ hτ).symm_apply_apply z.val

end

end Uniruledness.AbelianCover
