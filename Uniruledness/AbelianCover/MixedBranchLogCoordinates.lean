import Uniruledness.AbelianCover.BranchRelabeling
import Uniruledness.AbelianCover.BranchTripleChart
import Uniruledness.AbelianCover.LogCotangentEquationUnits

/-!
# Comparing the original branch equations with mixed logarithmic coordinates
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential

universe u

noncomputable section

variable (K A F : Type u) [CommRing K] [CommRing A] [IsDomain A] [Field F]
variable [Algebra K A] [Algebra K F] [Algebra A F] [IsScalarTower K A F] [IsFractionRing A F]

set_option maxHeartbeats 6300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Changing the denominator to a unit, discarding unit equations, and
using transverse coordinates leaves the actual logarithmic lattice of
a character unchanged inside the base rational differential module. -/
theorem mixedBranchCharacterLogCotangent_eq (s : Fin 4 → A) (hs : ∀ b, s b ≠ 0)
    (π : Equiv.Perm (Fin 4)) (v : Aˣ) (hv : s (π 3) = (v : A))
    (r : Fin 3 → A) (J : Finset (Fin 3))
    (hr : ∀ i ∈ J, r i = branchLocalRatio (s ∘ π) v i)
    (hUnit : ∀ i ∉ J, IsUnit (branchLocalRatio (s ∘ π) v i))
    (a : CoverCharacter) :
    let I := J.filter fun i => branchCharacterRelabel π a i ≠ 0
    equationLogCotangent K A F (fun i : Fin 3 => if i ∈ I then r i else 1) =
      equationLogCotangent K A F (fun b : {b : Fin 4 // branchResidue a b ≠ 0} => s b.val) := by
  let c := branchCharacterRelabel π a
  let t := branchLocalRatio (s ∘ π) v
  let I := J.filter fun i => c i ≠ 0
  let q (i : Fin 3) := if i ∈ I then r i else 1
  let T := {b : Fin 4 // branchResidue a b ≠ 0}
  let P := equationLogCotangent K A F q
  let Q := equationLogCotangent K A F (fun b : T => s b.val)
  let O := (KaehlerDifferential.map K K A F).range
  have hP : O ≤ P := le_sup_left
  have hQ : O ≤ Q := le_sup_left
  have hPLog : Submodule.span A (Set.range (fun i => equationDLog K A F (q i))) ≤ P := le_sup_right
  have hQLog : Submodule.span A (Set.range (fun b : T => equationDLog K A F (s b.val))) ≤ Q := le_sup_right
  have hPGen (i : Fin 3) : equationDLog K A F (q i) ∈ P :=
    hPLog (Submodule.subset_span ⟨i, rfl⟩)
  have hQGen (b : T) : equationDLog K A F (s b.val) ∈ Q :=
    hQLog (Submodule.subset_span ⟨b, rfl⟩)
  have hRatio (i : Fin 3) : equationDLog K A F (t i) =
      equationDLog K A F (↑v⁻¹ : A) + equationDLog K A F (s (π i.castSucc)) := by
    change equationDLog K A F ((↑v⁻¹ : A) * s (π i.castSucc)) = _
    exact equationDLog_mul K A F _ _ (v⁻¹).ne_zero (hs _)
  have hInv : equationDLog K A F (↑v⁻¹ : A) ∈ O :=
    equationDLog_unit_mem_regular K A F v⁻¹
  have hResidue (i : Fin 3) : branchResidue a (π i.castSucc) = (c i).val := by
    unfold branchResidue
    rw [← branchValue_relabel, branchValue_castSucc]
  have hOne : equationDLog K A F (1 : A) = 0 := by simp [equationDLog]
  change P = Q
  apply le_antisymm
  · refine sup_le hQ (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    change equationDLog K A F (q i) ∈ Q
    by_cases hi : i ∈ I
    · have hm := Finset.mem_filter.mp hi
      have hz : branchResidue a (π i.castSucc) ≠ 0 := by
        rw [hResidue]
        exact fun h => hm.2 (ZMod.val_injective 3 (by simpa only [ZMod.val_zero] using h))
      rw [show q i = t i from (if_pos hi).trans (hr i hm.1), hRatio]
      exact Q.add_mem (hQ hInv) (hQGen ⟨π i.castSucc, hz⟩)
    · rw [show q i = 1 from if_neg hi, hOne]
      exact Q.zero_mem
  · refine sup_le hP (Submodule.span_le.mpr ?_)
    rintro _ ⟨b, rfl⟩
    change equationDLog K A F (s b.val) ∈ P
    have hMem (j : Fin 4) : branchResidue a (π j) ≠ 0 → equationDLog K A F (s (π j)) ∈ P := by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · intro _
        rw [show Fin.last 3 = (3 : Fin 4) by decide, hv]
        exact hP (equationDLog_unit_mem_regular K A F v)
      · intro hb
        have hc : c i ≠ 0 := by
          intro hz
          apply hb
          rw [hResidue, hz, ZMod.val_zero]
        have ht : equationDLog K A F (t i) ∈ P := by
          by_cases hi : i ∈ J
          · have he : q i = t i := (if_pos (Finset.mem_filter.mpr ⟨hi, hc⟩)).trans (hr i hi)
            rw [← he]
            exact hPGen i
          · obtain ⟨w, hw⟩ := hUnit i hi
            rw [show t i = (w : A) from hw.symm]
            exact hP (equationDLog_unit_mem_regular K A F w)
        have hout := P.sub_mem ht (hP hInv)
        rw [hRatio, add_sub_cancel_left] at hout
        exact hout
    simpa only [Equiv.apply_symm_apply] using hMem (π.symm b.val)
      (by simpa only [Equiv.apply_symm_apply] using b.property)

end

end Uniruledness.AbelianCover
