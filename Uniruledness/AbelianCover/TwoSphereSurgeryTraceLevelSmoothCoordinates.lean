import Uniruledness.AbelianCover.TwoSphereSurgeryTraceLevelPieces
import Uniruledness.AbelianCover.QuadraticMorseLevelCoordinates

/-! The marked disk and cap parametrizations are smooth and have
smooth inverse coordinates on neighborhoods in the handle. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev HandleModel := Euc 3 × Euc 4
private abbrev LowerModel := (𝓡 2).prod (J (Euc 4))
private abbrev UpperModel := (J (Euc 3)).prod (𝓡 3)

local instance twoSphereTraceLevelCoreDimension : Fact (finrank ℝ (Euc 3) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
local instance twoSphereTraceLevelNormalDimension : Fact (finrank ℝ (Euc 4) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The marked lower disk parametrization is smooth into the
quadratic handle. -/
theorem twoSphereSurgeryTraceLowerHandleLevel_contMDiff  {τ l u b : ℝ}
    (hτ : 0 < τ) (hb : 0 < b) (ht : -τ ∈ Ioo l u) :
    ContMDiff (LowerModel) (J (HandleModel)) ∞
      (fun x : twoSphereSurgeryTraceLowerDisk b => (twoSphereSurgeryTraceLowerHandleLevel hτ hb ht x).val) := by
  apply (ContMDiff.subtypeVal_comp_iff (twoSphereSurgeryTraceHandle l u (τ + 2 * b ^ 2)) _).mp
  have hP : ContMDiff (LowerModel) (𝓡 2) ∞
      (fun x : twoSphereSurgeryTraceLowerDisk b => x.val.1) := contMDiff_fst.comp contMDiff_subtype_val
  have hV : ContMDiff (LowerModel) (J (Euc 4)) ∞
      (fun x : twoSphereSurgeryTraceLowerDisk b => x.val.2) := contMDiff_snd.comp contMDiff_subtype_val
  have hR : ContMDiff (LowerModel) (J ℝ) ∞
      (fun x : twoSphereSurgeryTraceLowerDisk b => Real.sqrt (τ + ‖x.val.2‖ ^ 2)) := by
    intro x
    have h : ContMDiffAt (LowerModel) (J ℝ) ∞ (fun z : twoSphereSurgeryTraceLowerDisk b =>
        τ + ‖z.val.2‖ ^ 2) x :=
      (contMDiff_const.add ((contDiff_norm_sq ℝ).contMDiff.comp hV)) x
    exact (Real.contDiffAt_sqrt (add_pos_of_pos_of_nonneg hτ (sq_nonneg _)).ne').contMDiffAt.comp x h
  exact (hR.smul ((contMDiff_coe_sphere (n := 2)).comp hP)).prodMk_space hV

/-- The marked upper cap parametrization is smooth into the
quadratic handle. -/
theorem twoSphereSurgeryTraceUpperHandleLevel_contMDiff  {τ l u b : ℝ}
    (hτ : 0 < τ) (hb : 0 < b) (ht : τ ∈ Ioo l u) :
    ContMDiff (UpperModel) (J (HandleModel)) ∞
      (fun x : twoSphereSurgeryCap b => (twoSphereSurgeryTraceUpperHandleLevel hτ hb ht x).val) := by
  apply (ContMDiff.subtypeVal_comp_iff (twoSphereSurgeryTraceHandle l u (τ + 2 * b ^ 2)) _).mp
  have hV : ContMDiff (UpperModel) (J (Euc 3)) ∞ (fun x : twoSphereSurgeryCap b => x.val.1) :=
    contMDiff_fst.comp contMDiff_subtype_val
  have hP : ContMDiff (UpperModel) (𝓡 3) ∞ (fun x : twoSphereSurgeryCap b => x.val.2) :=
    contMDiff_snd.comp contMDiff_subtype_val
  have hR : ContMDiff (UpperModel) (J ℝ) ∞
      (fun x : twoSphereSurgeryCap b => Real.sqrt (τ + ‖x.val.1‖ ^ 2)) := by
    intro x
    have h : ContMDiffAt (UpperModel) (J ℝ) ∞ (fun z : twoSphereSurgeryCap b =>
        τ + ‖z.val.1‖ ^ 2) x :=
      (contMDiff_const.add ((contDiff_norm_sq ℝ).contMDiff.comp hV)) x
    exact (Real.contDiffAt_sqrt (add_pos_of_pos_of_nonneg hτ (sq_nonneg _)).ne').contMDiffAt.comp x h
  exact hV.prodMk_space (hR.smul ((contMDiff_coe_sphere).comp hP))

set_option maxHeartbeats 9300000 in
/-- The inverse disk coordinates extend over an open part of the
handle containing the whole negative marked level in the handle. -/
theorem exists_twoSphereSurgeryTraceLowerHandleLevel_retraction  {τ l u b : ℝ}
    (hτ : 0 < τ) (hb : 0 < b) (ht : -τ ∈ Ioo l u) :
    let Y := twoSphereSurgeryTraceHandle l u (τ + 2 * b ^ 2)
    let D := twoSphereSurgeryTraceLowerHandleLevel hτ hb ht
    ∃ (O : Opens Y) (k : O → twoSphereSurgeryTraceLowerDisk b),
      ContMDiff (J (HandleModel)) (LowerModel) ∞ k ∧
      ∃ hO : ∀ z, (D z).val ∈ O, ∀ z, k ⟨(D z).val, hO z⟩ = z := by
  intro Y D
  let O : Opens Y := ⟨{x | x.val ∈ quadraticMorseLowerDomain (E := Euc 3) (V := Euc 4) ∧ ‖x.val.2‖ < b},
    ((quadraticMorseLowerDomain (E := Euc 3) (V := Euc 4)).isOpen.preimage continuous_subtype_val).inter
      (isOpen_lt (continuous_snd.comp continuous_subtype_val).norm continuous_const)⟩
  let L := quadraticMorseLowerDomain (E := Euc 3) (V := Euc 4)
  let j (x : O) : L := ⟨x.val.val, x.property.1⟩
  let k (x : O) : twoSphereSurgeryTraceLowerDisk b :=
    ⟨quadraticMorseLowerCoordinates (j x), mem_univ _, mem_ball_zero_iff.mpr x.property.2⟩
  have hJ : ContMDiff (J (HandleModel)) (J (HandleModel)) ∞ j := by
    apply (ContMDiff.subtypeVal_comp_iff L _).mp
    change ContMDiff (J (HandleModel)) (J (HandleModel)) ∞ (fun x : O => x.val.val)
    exact (contMDiff_subtype_val (U := Y)).comp (contMDiff_subtype_val (U := O))
  have hD (z : twoSphereSurgeryTraceLowerDisk b) : (D z).val ∈ O :=
    ⟨negativeQuadraticMorseLevel_mem_lowerDomain hτ (negativeQuadraticMorseLevel τ hτ z.val),
      mem_ball_zero_iff.mp z.property.2⟩
  refine ⟨O, k, (ContMDiff.subtypeVal_comp_iff (twoSphereSurgeryTraceLowerDisk b) _).mp
    ((quadraticMorseLowerCoordinates_contMDiff (m := 2)).comp hJ), hD, ?_⟩
  intro z
  apply Subtype.ext
  change (negativeQuadraticMorseLevel τ hτ).symm (negativeQuadraticMorseLevel τ hτ z.val) = z.val
  exact (negativeQuadraticMorseLevel τ hτ).symm_apply_apply z.val

set_option maxHeartbeats 9300000 in
/-- The inverse cap coordinates extend over an open part of the
handle containing the whole positive marked level in the handle. -/
theorem exists_twoSphereSurgeryTraceUpperHandleLevel_retraction  {τ l u b : ℝ}
    (hτ : 0 < τ) (hb : 0 < b) (ht : τ ∈ Ioo l u) :
    let Y := twoSphereSurgeryTraceHandle l u (τ + 2 * b ^ 2)
    let D := twoSphereSurgeryTraceUpperHandleLevel hτ hb ht
    ∃ (O : Opens Y) (k : O → twoSphereSurgeryCap b),
      ContMDiff (J (HandleModel)) (UpperModel) ∞ k ∧
      ∃ hO : ∀ z, (D z).val ∈ O, ∀ z, k ⟨(D z).val, hO z⟩ = z := by
  intro Y D
  let O : Opens Y := ⟨{x | x.val ∈ quadraticMorseUpperDomain (E := Euc 3) (V := Euc 4) ∧ ‖x.val.1‖ < b},
    ((quadraticMorseUpperDomain (E := Euc 3) (V := Euc 4)).isOpen.preimage continuous_subtype_val).inter
      (isOpen_lt (continuous_fst.comp continuous_subtype_val).norm continuous_const)⟩
  let L := quadraticMorseUpperDomain (E := Euc 3) (V := Euc 4)
  let j (x : O) : L := ⟨x.val.val, x.property.1⟩
  let k (x : O) : twoSphereSurgeryCap b := ⟨quadraticMorseUpperCoordinates (j x), x.property.2⟩
  have hJ : ContMDiff (J (HandleModel)) (J (HandleModel)) ∞ j := by
    apply (ContMDiff.subtypeVal_comp_iff L _).mp
    change ContMDiff (J (HandleModel)) (J (HandleModel)) ∞ (fun x : O => x.val.val)
    exact (contMDiff_subtype_val (U := Y)).comp (contMDiff_subtype_val (U := O))
  have hD (z : twoSphereSurgeryCap b) : (D z).val ∈ O :=
    ⟨positiveQuadraticMorseLevel_mem_upperDomain hτ (positiveQuadraticMorseLevel τ hτ z.val), z.property⟩
  refine ⟨O, k, (ContMDiff.subtypeVal_comp_iff (twoSphereSurgeryCap b) _).mp
    ((quadraticMorseUpperCoordinates_contMDiff).comp hJ), hD, ?_⟩
  intro z
  apply Subtype.ext
  change (positiveQuadraticMorseLevel τ hτ).symm (positiveQuadraticMorseLevel τ hτ z.val) = z.val
  exact (positiveQuadraticMorseLevel τ hτ).symm_apply_apply z.val

end

end Uniruledness.AbelianCover
