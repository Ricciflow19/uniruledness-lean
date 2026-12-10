import Uniruledness.AbelianCover.BranchCubicQuotient
import Mathlib.RingTheory.Ideal.Prime

/-!
# The projective incidence equations of the branch cover
-/

namespace Uniruledness.AbelianCover

open MvPolynomial

noncomputable section

variable {R : Type*} [CommRing R]

/-- After setting the fourth projective coordinate to one, these are
the four remaining coordinate expressions. -/
def branchIncidenceAffineCoordinate : Fin 4 → MvPolynomial (Fin 3) R :=
  Fin.lastCases 1 X

/-- Dehomogenize the projective pair relation on the fourth chart. -/
def branchIncidenceAffineEquation (s : Fin 4 → R) (ij : Fin 4 × Fin 4) :
    MvPolynomial (Fin 3) R :=
  branchIncidenceAffineCoordinate ij.2 ^ 3 * C (s ij.1) -
    branchIncidenceAffineCoordinate ij.1 ^ 3 * C (s ij.2)

private theorem branchIncidenceAffineEquation_last (s : Fin 4 → R) (i : Fin 3) :
    branchIncidenceAffineEquation s (3, i.castSucc) = branchCubicRelation s i := by
  simp [branchIncidenceAffineEquation, branchIncidenceAffineCoordinate, branchCubicRelation]

/-- On the base open where the fourth section is a unit, the full
projective incidence ideal is exactly the ideal of three cube equations. -/
theorem branchIncidenceAffineIdeal_eq (s : Fin 4 → R) (u : Rˣ) (hu : s 3 = ↑u) :
    Ideal.span (Set.range (branchIncidenceAffineEquation s)) =
      Ideal.span (Set.range (branchCubicRelation s)) := by
  let I := Ideal.span (Set.range (branchCubicRelation s))
  let w : Fin 4 → MvPolynomial (Fin 3) R := branchIncidenceAffineCoordinate
  let c : R →+* MvPolynomial (Fin 3) R := C
  have hR (i : Fin 4) : w i ^ 3 * c (s 3) - c (s i) ∈ I := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [w, branchIncidenceAffineCoordinate]
    · change w j.castSucc ^ 3 * c (s 3) - c (s j.castSucc) ∈ I
      simp only [w, branchIncidenceAffineCoordinate, Fin.lastCases_castSucc]
      exact Ideal.subset_span (Set.mem_range_self j)
  have hUnit : c (↑(u⁻¹) : R) * c (s 3) = 1 := by
    rw [← map_mul, hu, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    let v := branchIncidenceAffineEquation s (i, j)
    have hMul : c (s 3) * v =
        c (s i) * (w j ^ 3 * c (s 3) - c (s j)) -
        c (s j) * (w i ^ 3 * c (s 3) - c (s i)) := by
      change c (s 3) * (w j ^ 3 * c (s i) - w i ^ 3 * c (s j)) = _
      ring
    have hMem : c (s 3) * v ∈ I := by
      rw [hMul]
      exact I.sub_mem (I.mul_mem_left _ (hR j)) (I.mul_mem_left _ (hR i))
    have hCancel := I.mul_mem_left (c (↑(u⁻¹) : R)) hMem
    rw [← mul_assoc, hUnit, one_mul] at hCancel
    exact hCancel
  · rintro _ ⟨i, rfl⟩
    rw [← branchIncidenceAffineEquation_last]
    exact Ideal.subset_span (Set.mem_range_self (3, i.castSucc))

/-- On a projective incidence point, the branch sections and projective
coordinates have the same nonvanishing indices. -/
theorem branchIncidence_notMem_iff (s w : Fin 4 → R) (P : Ideal R) (hP : P.IsPrime)
    (hEq : ∀ i j, w j ^ 3 * s i - w i ^ 3 * s j ∈ P)
    (hs : ∃ i, s i ∉ P) (hw : ∃ i, w i ∉ P) (i : Fin 4) :
    s i ∉ P ↔ w i ∉ P := by
  have hCube (j : Fin 4) : w j ^ 3 ∈ P ↔ w j ∈ P :=
    hP.pow_mem_iff_mem 3 (by decide)
  constructor
  · intro hi hwi
    obtain ⟨j, hj⟩ := hw
    have hm : w j ^ 3 * s i ∈ P :=
      (sub_add_cancel _ _).symm ▸ P.add_mem (hEq i j) (P.mul_mem_right _ ((hCube i).mpr hwi))
    exact ((hP.mem_or_mem hm).resolve_left (fun h => hj ((hCube j).mp h))) hi
  · intro hi hsi
    obtain ⟨j, hj⟩ := hs
    have hm : w i ^ 3 * s j ∈ P :=
      (sub_add_cancel _ _).symm ▸ P.add_mem (hEq j i) (P.mul_mem_left _ hsi)
    exact ((hP.mem_or_mem hm).resolve_left (fun h => hi ((hCube i).mp h))) hj

end

end Uniruledness.AbelianCover
