import Uniruledness.AbelianCover.BranchProjectiveRadicalEvaluation
import Uniruledness.AbelianCover.ExplicitToricKummerFiber

/-!
# One homogeneous generic point for all branch charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance projectiveGenericBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev F := (toricScheme K).functionField

variable [CharZero (F K)]

private abbrev L := KummerField (hBranchRatio K)

private def genericBranchRadical {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) : Fin 3 → L K :=
  Classical.choose (exists_kummerField_radicals (hBranchRatio K) hζ (hBranchRatio_ne_zero K))

/-- The same normalized homogeneous radicals give the generic point in
every local branch chart of the toric construction. -/
def hBranchProjectiveGenericCoordinates {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    Fin 4 → L K :=
  Fin.lastCases 1 (genericBranchRadical K hζ)

private theorem genericCoordinates_fourth {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    hBranchProjectiveGenericCoordinates K hζ 3 = 1 := by
  change hBranchProjectiveGenericCoordinates K hζ (Fin.last 3) = 1
  simp only [hBranchProjectiveGenericCoordinates, Fin.lastCases_last]

theorem hBranchProjectiveGenericCoordinates_ne_zero {ζ : F K} (hζ : IsPrimitiveRoot ζ 3)
    (j : Fin 4) : hBranchProjectiveGenericCoordinates K hζ j ≠ 0 := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · change hBranchProjectiveGenericCoordinates K hζ 3 ≠ 0
    rw [genericCoordinates_fourth]
    exact one_ne_zero
  · simp only [hBranchProjectiveGenericCoordinates, Fin.lastCases_castSucc]
    have h := (Classical.choose_spec
      (exists_kummerField_radicals (hBranchRatio K) hζ (hBranchRatio_ne_zero K))).1 i
    change genericBranchRadical K hζ i ^ 3 = _ at h
    intro hz
    rw [show genericBranchRadical K hζ i ^ 3 = 0 by simp [hz]] at h
    exact (map_ne_zero_iff _ (algebraMap (F K) (L K)).injective).mpr (hBranchRatio_ne_zero K i) h.symm

theorem hBranchProjectiveGenericCoordinates_cube {ζ : F K} (hζ : IsPrimitiveRoot ζ 3)
    (i : MaximalChart) (j : Fin 4) :
    algebraMap (F K) (L K) (hBranchFunctionFieldValue K i j) =
      algebraMap (F K) (L K) (hBranchFunctionFieldValue K i 3) *
        hBranchProjectiveGenericCoordinates K hζ j ^ 3 := by
  refine Fin.lastCases ?_ (fun b => ?_) j
  · change algebraMap (F K) (L K) (hBranchFunctionFieldValue K i 3) =
      algebraMap (F K) (L K) (hBranchFunctionFieldValue K i 3) * hBranchProjectiveGenericCoordinates K hζ 3 ^ 3
    rw [genericCoordinates_fourth, one_pow, mul_one]
  · simp only [hBranchProjectiveGenericCoordinates, Fin.lastCases_castSucc]
    have h := (Classical.choose_spec
      (exists_kummerField_radicals (hBranchRatio K) hζ (hBranchRatio_ne_zero K))).1 b
    change genericBranchRadical K hζ b ^ 3 = _ at h
    rw [h, ← map_mul, mul_comm (hBranchFunctionFieldValue K i 3)]
    congr 1
    exact ((eq_div_iff (hBranchFunctionFieldValue_ne_zero K i 3)).mp
      (hBranchRatio_eq_localQuotient K i b)).symm

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each normalized local radical, evaluated in the actual Kummer field,
is the corresponding ratio of the fixed homogeneous generic coordinates. -/
theorem hBranchGenericFiberEquiv_relabelRadical {ζ : F K} (hζ : IsPrimitiveRoot ζ 3)
    (i : MaximalChart) (π : Equiv.Perm (Fin 4)) (j : Fin 3) :
    let s := hBranchFunctionFieldValue K i
    let u := Units.mk0 (s (π 3)) (hBranchFunctionFieldValue_ne_zero K i (π 3))
    let w := hBranchProjectiveGenericCoordinates K hζ
    hBranchGenericFiberEquiv K i hζ
        ((branchAlgebraRelabelEquiv s π).symm (branchRadical (s ∘ π) u j)) =
      w (π j.castSucc) / w (π 3) := by
  let s := hBranchFunctionFieldValue K i
  let w := hBranchProjectiveGenericCoordinates K hζ
  let a := algebraMap (F K) (L K) (s 3)
  let u := Units.mk0 (s (π 3)) (hBranchFunctionFieldValue_ne_zero K i (π 3))
  let c := (branchCharacterRelabel π).symm (branchCoordinateCharacter j)
  let r : F K := ↑u⁻¹
  have hw (b : Fin 4) : w b ≠ 0 := hBranchProjectiveGenericCoordinates_ne_zero K hζ b
  have hc (b : Fin 4) : algebraMap (F K) (L K) (s b) = a * w b ^ 3 :=
    hBranchProjectiveGenericCoordinates_cube K hζ i b
  have hOne : w 3 = 1 := genericCoordinates_fourth K hζ
  have h (b : Fin 3) : (w b.castSucc / w 3) ^ 3 * algebraMap (F K) (L K) (s 3) =
      algebraMap (F K) (L K) (s b.castSucc) := by
    rw [hOne, div_one, hc b.castSucc]
    exact mul_comm _ _
  have hp (b : Fin 3) : (w (π b.castSucc) / w (π 3)) ^ 3 *
      algebraMap (F K) (L K) ((s ∘ π) 3) = algebraMap (F K) (L K) ((s ∘ π) b.castSucc) := by
    change _ * algebraMap (F K) (L K) (s (π 3)) = algebraMap (F K) (L K) (s (π b.castSucc))
    rw [hc (π 3), hc (π b.castSucc), div_pow]
    field_simp [hw]
    <;> ring
  have hE (z : BranchAlgebra s) :
      hBranchGenericFiberEquiv K i hζ z = evaluateBranchRadicals s (fun b => w b.castSucc / w 3) h z := by
    have hh (b : Fin 3) : w b.castSucc / w 3 = genericBranchRadical K hζ b := by
      rw [hOne, div_one]
      simp only [w, hBranchProjectiveGenericCoordinates, Fin.lastCases_castSucc]
    have ht (b : Fin 3) : genericBranchRadical K hζ b ^ 3 * algebraMap (F K) (L K) (s 3) =
        algebraMap (F K) (L K) (s b.castSucc) := by
      simpa only [hh b] using h b
    change evaluateBranchRadicals s (genericBranchRadical K hζ) ht z = _
    have hEval (t : Fin 3 → L K)
        (ht' : ∀ b, t b ^ 3 * algebraMap (F K) (L K) (s 3) = algebraMap (F K) (L K) (s b.castSucc))
        (hEq : t = genericBranchRadical K hζ) :
        evaluateBranchRadicals s (genericBranchRadical K hζ) ht z = evaluateBranchRadicals s t ht' z := by
      subst t
      rfl
    exact hEval _ h (funext hh)
  have hR : branchAlgebraRelabelEquiv s π (branchBasis s c r) = branchRadical (s ∘ π) u j := by
    rw [branchAlgebraRelabelEquiv_basis]
    change branchBasis (s ∘ π) (branchCharacterRelabel π ((branchCharacterRelabel π).symm _)) r =
      branchBasis (s ∘ π) (branchCoordinateCharacter j) r
    rw [AddEquiv.apply_symm_apply]
  change hBranchGenericFiberEquiv K i hζ
    ((branchAlgebraRelabelEquiv s π).symm (branchRadical (s ∘ π) u j)) = _
  rw [← hR, AlgEquiv.symm_apply_apply, hE,
    ← evaluateBranchRadicals_relabel_projective_basis s π w a hw hc h hp]
  rw [hR]
  exact evaluateBranchRadicals_radical (s ∘ π) u rfl _ hp j

end

end Uniruledness.AbelianCover
