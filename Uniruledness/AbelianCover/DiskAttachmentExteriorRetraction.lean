import Uniruledness.AbelianCover.DiskAttachmentOpenCover
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Analysis.Normed.Module.Basic

/-! The exterior open set of an attached disk retracts
onto the lower set by radial expansion of the shell. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped unitInterval

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]

/-- Expanding the attached disk shell radially fixes the
lower set and gives a deformation retraction of the exterior
open set onto that lower set. -/
theorem exists_diskAttachmentExterior_retraction {R r : ℝ} (hr₀ : 0 ≤ r) (hr : r < R)
    (L : Set M) (hClosed : IsClosed L) (e : C(closedBall (0 : E) R, M)) (hE : IsClosedEmbedding e)
    (hL : ∀ v : closedBall (0 : E) R, e v ∈ L ↔ v.val ∈ sphere 0 R) :
    let U := diskAttachmentExterior L e r
    ∃ H : ContinuousMap.HomotopyEquiv U L,
      (∀ z : L, (H.invFun z).val.val = z.val) ∧
      ∀ (z : U) (v : closedBall (0 : E) R), z.val.val = e v → ∀ hv : r < ‖v.val‖,
        (H.toFun z).val = e ⟨(R / ‖v.val‖) • v.val,
          mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hr₀.trans_lt hr) (hr₀.trans_lt hv)),
              div_mul_cancel₀ _ (hr₀.trans_lt hv).ne'])⟩ := by
  classical
  let W := diskAttachmentCarrier L e
  let U := diskAttachmentExterior L e r
  let F (z : U) : M := z.val.val
  have hF : Continuous F := continuous_subtype_val.comp continuous_subtype_val
  let C := closedBall (0 : E) R
  let A := (F ∘ Prod.snd : I × U → M) ⁻¹' range e
  let B := (F ∘ Prod.snd : I × U → M) ⁻¹' L
  have hA : IsClosed A := hE.isClosed_range.preimage (hF.comp continuous_snd)
  have hB : IsClosed B := hClosed.preimage (hF.comp continuous_snd)
  have hCover : A ∪ B = univ := eq_univ_of_forall fun z => z.2.val.property.symm
  let D := hE.isEmbedding.toHomeomorph
  let v (z : A) : C := D.symm ⟨F z.val.2, z.property⟩
  have hV : Continuous v :=
    D.symm.continuous.comp (((hF.comp continuous_snd).comp continuous_subtype_val).subtype_mk _)
  have hEV (z : A) : e (v z) = F z.val.2 := congrArg Subtype.val (D.apply_symm_apply ⟨_, z.property⟩)
  have hVSmall (z : A) : r < ‖(v z).val‖ := by
    by_contra! h
    exact z.val.2.property ⟨v z, h, hEV z⟩
  have hVLarge (z : A) : ‖(v z).val‖ ≤ R := mem_closedBall_zero_iff.mp (v z).property
  let t (z : A) := (z.val.1 : ℝ)
  have ht : Continuous t := (continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val
  let scale (z : A) := 1 - t z + t z * (R / ‖(v z).val‖)
  have hScalePos (z : A) : 0 ≤ scale z :=
    add_nonneg (sub_nonneg.mpr z.val.1.property.2)
      (mul_nonneg z.val.1.property.1 (div_nonneg (hr₀.trans hr.le) (norm_nonneg _)))
  have hScaleCont : Continuous scale :=
    (continuous_const.sub ht).add (ht.mul (continuous_const.div
      (continuous_norm.comp (continuous_subtype_val.comp hV)) (fun z => (hr₀.trans_lt (hVSmall z)).ne')))
  let w (z : A) : E := scale z • (v z).val
  have hw : Continuous w := hScaleCont.smul (continuous_subtype_val.comp hV)
  have hNorm (z : A) : ‖w z‖ = (1 - t z) * ‖(v z).val‖ + t z * R := by
    have hNZ := (hr₀.trans_lt (hVSmall z)).ne'
    change ‖scale z • (v z).val‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hScalePos z)]
    dsimp [scale]
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hNZ]
  have hwLower (z : A) : r < ‖w z‖ := by
    have hm : ‖(v z).val‖ ≤ ‖w z‖ := by
      rw [hNorm]
      dsimp [t]
      nlinarith [mul_nonneg z.val.1.property.1 (sub_nonneg.mpr (hVLarge z))]
    exact (hVSmall z).trans_le hm
  have hwUpper (z : A) : ‖w z‖ ≤ R := by
    rw [hNorm]
    dsimp [t]
    nlinarith [mul_nonneg (sub_nonneg.mpr z.val.1.property.2) (sub_nonneg.mpr (hVLarge z))]
  let wC (z : A) : C := ⟨w z, mem_closedBall_zero_iff.mpr (hwUpper z)⟩
  have hWC : Continuous wC := hw.subtype_mk _
  have hFixed (z : A) (hz : z.val ∈ B) : wC z = v z := by
    have hMem : e (v z) ∈ L := hEV z ▸ hz
    have hNormV := mem_sphere_zero_iff_norm.mp ((hL _).mp hMem)
    apply Subtype.ext
    change scale z • (v z).val = (v z).val
    have hOne : scale z = 1 := by
      dsimp [scale]
      rw [hNormV, div_self (hr₀.trans_lt hr).ne']
      ring
    rw [hOne, one_smul]
  let H (z : I × U) : M := if h : z ∈ A then e (wC ⟨z, h⟩) else F z.2
  have hOn (z : I × U) (hz : z ∈ A) : H z = e (wC ⟨z, hz⟩) := dite_eq_left hz
  have hOff (z : I × U) (hz : z ∉ A) : H z = F z.2 := dite_eq_right hz
  have hHA : ContinuousOn H A := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (e.continuous.comp hWC).congr fun z => (hOn z.val z.property).symm
  have hHBPoint (z : I × U) (hz : z ∈ B) : H z = F z.2 := by
    by_cases h : z ∈ A
    · rw [hOn z h, hFixed ⟨z, h⟩ hz, hEV]
    · exact hOff z h
  have hHB : ContinuousOn H B := (hF.comp continuous_snd).continuousOn.congr hHBPoint
  have hH : Continuous H := continuousOn_univ.mp (hCover ▸ hHA.union_of_isClosed hHB hA hB)
  have hHW (z : I × U) : H z ∈ W := by
    by_cases h : z ∈ A
    · rw [hOn z h]
      exact Or.inr (mem_range_self _)
    · rw [hOff z h]
      exact z.2.val.property
  have hHU (z : I × U) : (⟨H z, hHW z⟩ : W) ∈ U := by
    by_cases h : z ∈ A
    · rintro ⟨v', hv', he⟩
      change e v' = H z at he
      rw [hOn z h] at he
      have he' := hE.injective he
      have hBound : ‖(wC ⟨z, h⟩).val‖ ≤ r := he' ▸ hv'
      exact (hwLower ⟨z, h⟩).not_ge hBound
    · intro he
      change H z ∈ e '' {w : C | ‖w.val‖ ≤ r} at he
      rw [hOff z h] at he
      exact z.2.property he
  let P (z : I × U) : U := ⟨⟨H z, hHW z⟩, hHU z⟩
  have hP : Continuous P := (hH.subtype_mk _).subtype_mk _
  have hStart (z : U) : P (0, z) = z := by
    apply Subtype.ext
    apply Subtype.ext
    change H (0, z) = F z
    by_cases hz : (0, z) ∈ A
    · have he : wC ⟨(0, z), hz⟩ = v ⟨(0, z), hz⟩ := by
        apply Subtype.ext
        change ((1 - (0 : ℝ) + 0 * (R / ‖(v ⟨(0, z), hz⟩).val‖)) • (v ⟨(0, z), hz⟩).val) = _
        simp
      rw [hOn (0, z) hz, he, hEV]
    · exact hOff (0, z) hz
  have hEndL (z : U) : H (1, z) ∈ L := by
    by_cases hz : (1, z) ∈ A
    · rw [hOn (1, z) hz, hL, mem_sphere_zero_iff_norm]
      change ‖w ⟨(1, z), hz⟩‖ = R
      rw [hNorm]
      change (1 - 1) * ‖(v ⟨(1, z), hz⟩).val‖ + 1 * R = R
      ring
    · rw [hOff (1, z) hz]
      exact z.val.property.resolve_right hz
  let s : C(U, L) := ⟨fun z => ⟨H (1, z), hEndL z⟩,
    (hH.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hIn (z : L) : (⟨z.val, Or.inl z.property⟩ : W) ∈ U := by
    rintro ⟨v', hv', hvEq⟩
    have hvL : e v' ∈ L := hvEq.symm ▸ z.property
    have he := mem_sphere_zero_iff_norm.mp ((hL v').mp hvL)
    exact hr.not_ge (he ▸ hv')
  let j : C(L, U) := ⟨fun z => ⟨⟨z.val, Or.inl z.property⟩, hIn z⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have hEnd (z : U) : P (1, z) = j (s z) := Subtype.ext (Subtype.ext rfl)
  have hBack : s.comp j = ContinuousMap.id L := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact hHBPoint (1, j z) z.property
  refine ⟨⟨s, j, ?_, hBack.symm ▸ ContinuousMap.Homotopic.refl _⟩, fun _ => rfl, ?_⟩
  · exact ⟨(show (ContinuousMap.id U).Homotopy (j.comp s) from ⟨⟨P, hP⟩, hStart, hEnd⟩).symm⟩
  · intro z v₀ hz hv
    have hA₀ : (1, z) ∈ A := ⟨v₀, hz.symm⟩
    have hX : v ⟨(1, z), hA₀⟩ = v₀ := hE.injective ((hEV ⟨(1, z), hA₀⟩).trans hz)
    change H (1, z) = _
    rw [hOn (1, z) hA₀]
    apply congrArg e
    apply Subtype.ext
    change (1 - 1 + 1 * (R / ‖(v ⟨(1, z), hA₀⟩).val‖)) • (v ⟨(1, z), hA₀⟩).val = _
    rw [hX]
    simp

end

end Uniruledness.AbelianCover
