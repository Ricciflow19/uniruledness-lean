import Uniruledness.AbelianCover.OnePointComplexProjectionObstruction
import Uniruledness.AbelianCover.UnitSquareOnePointComplex

/-! An exterior sphere can be added to a based dual sphere without
changing its marked unit disc. Compress its original square into the
first half of the concatenation, while preserving the boundary and
the based second homotopy class. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped unitInterval OnePoint Topology.Homotopy

noncomputable section

private abbrev Q := Fin 2 → I

private def compressSecond (t : I) : I :=
  ⟨if t.val ≤ 3 / 4 then t.val / 2 else (5 / 2) * t.val - 3 / 2, by
    split_ifs <;> constructor <;> linarith [t.property.1, t.property.2]⟩

private theorem continuous_compressSecond : Continuous compressSecond := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.div_const 2).if_le
    (continuous_const.mul continuous_subtype_val |>.sub continuous_const)
    continuous_subtype_val continuous_const (fun t h => by rw [h]; norm_num)

private theorem compressSecond_zero : compressSecond 0 = 0 := by
  apply Subtype.ext
  norm_num [compressSecond]

private theorem compressSecond_one : compressSecond 1 = 1 := by
  apply Subtype.ext
  norm_num [compressSecond]

private theorem compressSecond_left (t : I) (ht : t.val ≤ 3 / 4) :
    (compressSecond t).val = t.val / 2 := ite_eq_left ht

private theorem compressSecond_le_threeEighths (t : I) (ht : (compressSecond t).val ≤ 3 / 8) :
    t.val ≤ 3 / 4 := by
  by_contra! h
  change (if t.val ≤ 3 / 4 then t.val / 2 else (5 / 2) * t.val - 3 / 2) ≤ 3 / 8 at ht
  rw [ite_eq_right h.not_ge] at ht
  linarith

private def compressCube (z : Q) : Q := update z 1 (compressSecond (z 1))

private theorem continuous_compressCube : Continuous compressCube := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_compressSecond.comp (continuous_apply 1)

private theorem compressCube_boundary {z : Q} (hz : z ∈ Cube.boundary (Fin 2)) :
    compressCube z ∈ Cube.boundary (Fin 2) := by
  obtain ⟨i, hi⟩ := hz
  fin_cases i
  · exact ⟨0, hi⟩
  · refine ⟨1, ?_⟩
    rcases hi with h | h
    · left
      change z 1 = 0 at h
      change compressSecond (z 1) = 0
      rw [h, compressSecond_zero]
    · right
      change z 1 = 1 at h
      change compressSecond (z 1) = 1
      rw [h, compressSecond_one]

variable {X : Type*} [TopologicalSpace X] {x : X}

private def compressGenLoop (p : GenLoop (Fin 2) X x) : GenLoop (Fin 2) X x :=
  ⟨p.val.comp ⟨compressCube, continuous_compressCube⟩,
    fun _ hz => GenLoop.boundary p _ (compressCube_boundary hz)⟩

set_option maxHeartbeats 5000000 in
private theorem compressGenLoop_homotopicRel (p : GenLoop (Fin 2) X x) :
    p.val.HomotopicRel (compressGenLoop p).val (Cube.boundary (Fin 2)) := by
  let c (t : I) (z : Q) : I :=
    ⟨(1 - t.val) * (z 1).val + t.val * (compressSecond (z 1)).val, by
      constructor
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (z 1).property.1)
          (mul_nonneg t.property.1 (compressSecond (z 1)).property.1)
      · have h := add_le_add
          (mul_le_mul_of_nonneg_left (z 1).property.2 (sub_nonneg.mpr t.property.2))
          (mul_le_mul_of_nonneg_left (compressSecond (z 1)).property.2 t.property.1)
        linarith⟩
  let C (v : I × Q) : Q := update v.2 1 (c v.1 v.2)
  have hC : Continuous C := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_apply 0).comp continuous_snd
    · apply Continuous.subtype_mk
      have ht : Continuous (fun v : I × Q => v.1.val) := continuous_subtype_val.comp continuous_fst
      have hz : Continuous (fun v : I × Q => (v.2 1).val) :=
        continuous_subtype_val.comp ((continuous_apply 1).comp continuous_snd)
      have hc : Continuous (fun v : I × Q => (compressSecond (v.2 1)).val) :=
        continuous_subtype_val.comp (continuous_compressSecond.comp ((continuous_apply 1).comp continuous_snd))
      exact ((continuous_const.sub ht).mul hz).add (ht.mul hc)
  refine ⟨{
    toHomotopy := ⟨⟨p ∘ C, p.val.continuous.comp hC⟩, ?_, ?_⟩
    prop' := ?_ }⟩
  · intro z
    change p (C (0, z)) = p z
    apply congrArg p
    funext i
    fin_cases i
    · rfl
    · apply Subtype.ext
      change (1 - (0 : ℝ)) * (z 1).val + 0 * (compressSecond (z 1)).val = (z 1).val
      ring
  · intro z
    change p (C (1, z)) = p (compressCube z)
    apply congrArg p
    funext i
    fin_cases i
    · rfl
    · apply Subtype.ext
      change (1 - (1 : ℝ)) * (z 1).val + 1 * (compressSecond (z 1)).val = (compressSecond (z 1)).val
      ring
  · intro t z hz
    change p (C (t, z)) = p z
    rw [GenLoop.boundary p z hz]
    apply GenLoop.boundary p
    obtain ⟨i, hi⟩ := hz
    fin_cases i
    · exact ⟨0, hi⟩
    · refine ⟨1, ?_⟩
      rcases hi with h | h
      · left
        apply Subtype.ext
        change (1 - t.val) * (z 1).val + t.val * (compressSecond (z 1)).val = 0
        change z 1 = 0 at h
        rw [h, compressSecond_zero]
        norm_num
      · right
        apply Subtype.ext
        change (1 - t.val) * (z 1).val + t.val * (compressSecond (z 1)).val = 1
        change z 1 = 1 at h
        rw [h, compressSecond_one]
        change (1 - t.val) * 1 + t.val * 1 = 1
        ring

private theorem compressCube_restored_of_left (z : Q) (hz : (z 1).val ≤ 3 / 4) :
    update (compressCube z) 1 (projIcc 0 1 zero_le_one (2 * ((compressCube z) 1).val)) = z := by
  funext i
  fin_cases i
  · rfl
  · change update (compressCube z) 1 (projIcc 0 1 zero_le_one (2 * ((compressCube z) 1).val)) 1 = z 1
    rw [update_self]
    apply Subtype.ext
    have h : 2 * ((compressCube z) 1).val = (z 1).val := by
      change 2 * (compressSecond (z 1)).val = _
      rw [compressSecond_left _ hz]
      ring
    rw [h, projIcc_val]

set_option maxHeartbeats 9500000 in
/-- The sum of two based spheres can be realized with the first
sphere's unit complex disc unchanged. Every value comes either
from the first sphere, with its origin occurring only at the new
origin, or from the second sphere. -/
theorem exists_sphere_sum_preserving_marked_disc
    (f g : C(OnePoint ℂ, X)) (hf : f ∞ = x) (hg : g ∞ = x) :
    ∃ (F : C(OnePoint ℂ, X)) (hF : F ∞ = x),
      (∀ z : ℂ, ‖z‖ ≤ 1 → F (z : OnePoint ℂ) = f z) ∧
      (∀ z : OnePoint ℂ, (∃ w, F z = f w ∧
        (w = ((0 : ℂ) : OnePoint ℂ) → z = ((0 : ℂ) : OnePoint ℂ))) ∨ ∃ w, F z = g w) ∧
      (Quotient.mk'' (onePointComplexGenLoop F hF) : HomotopyGroup (Fin 2) X x) =
        Quotient.mk'' (GenLoop.transAt 1 (onePointComplexGenLoop f hf) (onePointComplexGenLoop g hg)) := by
  let p := onePointComplexGenLoop f hf
  let q := onePointComplexGenLoop g hg
  let P := GenLoop.transAt 1 p q
  let R := compressGenLoop P
  let F := onePointComplexSphereOfGenLoop R
  have hF : F ∞ = x := onePointComplexSphereOfGenLoop_apply_infty R
  have hEval (z : I × I) : F (unitSquareOnePointComplex z) = P (compressCube ![z.1, z.2]) :=
    onePointComplexSphereOfGenLoop_apply_square R z
  have hLeft (z : I × I) (hz : z.2.val ≤ 3 / 4) :
      F (unitSquareOnePointComplex z) = f (unitSquareOnePointComplex z) := by
    rw [hEval]
    change GenLoop.transAt 1 p q (compressCube ![z.1, z.2]) = _
    rw [GenLoop.transAt, GenLoop.coe_copy]
    have h : ((compressCube ![z.1, z.2]) 1).val ≤ 1 / 2 := by
      change (compressSecond z.2).val ≤ _
      rw [compressSecond_left _ hz]
      linarith
    rw [ite_eq_left h, compressCube_restored_of_left _ hz]
    rfl
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hw⟩ := unitSquareOnePointComplex_surjective (z : OnePoint ℂ)
    rw [← hw]
    exact hLeft w (unitSquareOnePointComplex_second_le_threeQuarters w z hw hz)
  · intro z
    obtain ⟨w, rfl⟩ := unitSquareOnePointComplex_surjective z
    rw [hEval]
    dsimp only [P]
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs with h
    · let t := projIcc 0 1 zero_le_one (2 * ((compressCube ![w.1, w.2]) 1).val)
      let z' := unitSquareOnePointComplex (w.1, t)
      have he : update (compressCube ![w.1, w.2]) 1 t = ![w.1, t] := by
        funext i
        fin_cases i <;> rfl
      rw [he]
      refine Or.inl ⟨z', rfl, fun hZero => ?_⟩
      have ht := unitSquareOnePointComplex_second_le_threeQuarters (w.1, t) 0 hZero (by norm_num)
      have hVal : t.val = 2 * (compressSecond w.2).val := by
        let T : I := ⟨2 * (compressSecond w.2).val, ⟨mul_nonneg (by norm_num) (compressSecond w.2).property.1, by
          change (compressSecond w.2).val ≤ 1 / 2 at h
          linarith⟩⟩
        change (projIcc 0 1 zero_le_one T.val).val = T.val
        rw [projIcc_val]
      have hCompress : (compressSecond w.2).val ≤ 3 / 8 := by linarith
      have hw := compressSecond_le_threeEighths w.2 hCompress
      have hT : t = w.2 := by
        apply Subtype.ext
        rw [hVal, compressSecond_left _ hw]
        ring
      change unitSquareOnePointComplex w = _
      change unitSquareOnePointComplex (w.1, t) = ((0 : ℂ) : OnePoint ℂ) at hZero
      rw [hT] at hZero
      exact hZero
    · let t := projIcc 0 1 zero_le_one (2 * ((compressCube ![w.1, w.2]) 1).val - 1)
      have he : update (compressCube ![w.1, w.2]) 1 t = ![w.1, t] := by
        funext i
        fin_cases i <;> rfl
      rw [he]
      exact Or.inr ⟨unitSquareOnePointComplex (w.1, t), rfl⟩
  · rw [onePointComplexGenLoop_sphereOfGenLoop]
    exact Quotient.sound ((compressGenLoop_homotopicRel P).symm)

end

end Uniruledness.AbelianCover
